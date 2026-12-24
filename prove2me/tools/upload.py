#!/usr/bin/env python3
"""Upload a prepared package to Prove2Me, following Phase 7 of its full-project guide.

    upload.py <package_dir>            # dry run: prints what would be sent, sends nothing
    upload.py <package_dir> --live     # really uploads (needs PROVE2ME_API_KEY)
    upload.py <package_dir> --only=A,B # only these theorems and their solutions (definitions always)

Order: definitions (dependencies first), then theorem statements (leaves first, targets included),
then solutions via /verify (leaves first). Every accepted item is recorded in
<package_dir>/upload_state.json, so an interrupted run can be restarted safely: items already
recorded are skipped. Uploaded items are immutable on the platform.

Before the first live run, check the request shapes against https://prove2.me/skill.md and
https://prove2.me/references/prove.md (they were written against skill.md v0.14.5), and confirm
GET /environments still lists the Mathlib revision in the manifest.
"""
import json, os, sys, time, urllib.error, urllib.request, urllib.parse, uuid

API = 'https://prove2.me/api/v1'
pkg = sys.argv[1]; LIVE = '--live' in sys.argv
man = json.load(open(os.path.join(pkg, 'upload_manifest.json')))
ONLY = next((a.split('=', 1)[1].split(',') for a in sys.argv if a.startswith('--only=')), None)
if ONLY:  # upload only these theorems (and their solutions), e.g. to test the server's limits first
    man['theorems'] = [t for t in man['theorems'] if t['theorem_name'] in ONLY]
    man['solutions'] = [s for s in man['solutions'] if s['theorem_name'] in ONLY]
STATE = os.path.join(pkg, 'upload_state.json')
state = json.load(open(STATE)) if os.path.exists(STATE) else {'definitions': {}, 'theorems': {}, 'solutions': {}}
import threading
from concurrent.futures import ThreadPoolExecutor
LOCK = threading.RLock()
WORKERS = 8  # parallel jobs; the server allows 100 queued publish jobs per account
def setp(d, k, v=None, delete=False):
    with LOCK:
        if delete: d.pop(k, None)
        else: d[k] = v
        save()
def save():
    with LOCK:
        tmp = STATE + '.tmp'; json.dump(state, open(tmp, 'w'), indent=1); os.replace(tmp, STATE)

_token = {'value': None, 'at': 0}
def token():
  with LOCK:
    if time.time() - _token['at'] > 50 * 60:  # access tokens last one hour
        key = os.environ['PROVE2ME_API_KEY']
        r = call('POST', '/agent/refresh', {'api_key': key}, auth=False)
        _token['value'] = r.get('access_token') or r.get('token'); _token['at'] = time.time()
    return _token['value']

def call(method, path, body=None, auth=True, form=None):
    url = API + path
    headers = {'Accept': 'application/json'}
    data = None
    if form is not None:
        boundary = uuid.uuid4().hex
        parts = []
        for k, v in form.items():
            if isinstance(v, tuple):  # (filename, content)
                parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"; filename="{v[0]}"\r\n'
                             f'Content-Type: text/plain\r\n\r\n{v[1]}\r\n')
            else:
                parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n')
        data = (''.join(parts) + f'--{boundary}--\r\n').encode()
        headers['Content-Type'] = f'multipart/form-data; boundary={boundary}'
    elif body is not None:
        data = json.dumps(body).encode(); headers['Content-Type'] = 'application/json'
    if auth: headers['Authorization'] = 'Bearer ' + token()
    req = urllib.request.Request(url, data=data, method=method, headers=headers)
    with urllib.request.urlopen(req, timeout=120) as resp:
        return json.loads(resp.read() or b'{}')

def call_retry(method, path, body=None, form=None):
    """POST with a wait-and-retry on 429 (at most 100 queued publish jobs per account)."""
    while True:
        try:
            return call(method, path, body, form=form)
        except urllib.error.HTTPError as e:
            if e.code != 429: raise SystemExit(f'{method} {path}: HTTP {e.code} {e.read()[:2000]!r}')
            print('429: queue full, waiting 30 s'); time.sleep(30)

def poll(path, ok, bad, wait):
    while True:
        j = call('GET', path)
        st = j.get('status')
        if st in ok: return j
        if st in bad: return j
        time.sleep(wait)

def publish(kind, key, path, body):
    """submit-problem / submit-definition answer 202 with {"jobs": [{"job_id", "name"}], "errors": [...]}.
    The job id is recorded before polling, so an interrupted run resumes by polling, not resubmitting.
    ERROR (server fault) is resubmitted unchanged, up to three times; FAILED stops the run."""
    pend = state.setdefault('pending', {})
    pk = f'{kind}:{key}'
    for attempt in range(3):
        if pk not in pend:
            r = call_retry('POST', path, body)
            if r.get('errors'): raise SystemExit(f'{key} rejected before queueing: {json.dumps(r["errors"])[:2000]}')
            jid = r.get('job_id') or r['jobs'][0]['job_id']
            setp(pend, pk, jid)
        j = poll(f'/publish-jobs/{pend[pk]}', ('PUBLISHED',), ('FAILED', 'ERROR'), 5)
        if j['status'] == 'PUBLISHED':
            setp(pend, pk, delete=True); return j
        if j['status'] == 'FAILED':
            raise SystemExit(f'publish job {pend[pk]} FAILED: {j.get("error_message", "")[:2000]}')
        setp(pend, pk, delete=True)  # ERROR: resubmit
    raise SystemExit(f'{key}: publish job kept returning ERROR')

def verify(key, form):
    pend = state.setdefault('pending', {})
    pk = f'solutions:{key}'
    if pk not in pend:
        setp(pend, pk, call_retry('POST', '/verify', form=form)['submission_id'])
    j = poll('/verify?' + urllib.parse.urlencode({'submission_id': pend[pk]}),
             ('ACCEPTED', 'SKETCH_ACCEPTED'), ('CE', 'WA', 'SORRY', 'FAILED', 'ERROR'), 15)
    if j.get('status') not in ('ACCEPTED', 'SKETCH_ACCEPTED'):
        raise SystemExit(f'submission {pend[pk]} {j.get("status")}: {json.dumps(j)[:2000]}')
    setp(pend, pk, delete=True); return j

def theorem_id(name):
    if name in state['theorems']: return state['theorems'][name]
    r = call('GET', '/theorems?' + urllib.parse.urlencode({'q': name.split('.')[-1]}))
    items = r if isinstance(r, list) else r.get('theorems', r.get('items', []))
    for t in items:
        if t.get('theorem_name') == name: return t.get('id') or t.get('theorem_id')
    raise SystemExit(f'theorem {name} not found on the server')

def step(kind, key, payload_desc, fn):
    if key in state[kind]:
        print(f'skip {kind} {key} (already uploaded)'); return
    if not LIVE:
        print(f'[dry run] {kind}: {payload_desc}'); return
    setp(state[kind], key, fn()); print(f'done {kind} {key} -> {state[kind][key]}')

def waves(names, deps):
    """Group names into waves: every name comes after all of its dependencies."""
    level = {}
    def lv(n):
        if n not in level:
            level[n] = 0
            level[n] = 1 + max([lv(d) for d in deps(n) if d in names] or [-1])
        return level[n]
    for n in names: lv(n)
    return [[n for n in names if level[n] == k] for k in range(max(level.values(), default=-1) + 1)]

def run_wave(jobs):
    """jobs: list of (kind, key, desc, fn). Runs them in parallel; stops the run on the first failure."""
    if not LIVE:
        for j in jobs: step(*j)
        return
    with ThreadPoolExecutor(WORKERS) as ex:
        futs = [ex.submit(step, *j) for j in jobs]
        for f in futs: f.result()

# 1. definitions, in waves of their imports
defs = {d['definition_name']: d for d in man['definitions']}
for wave in waves(list(defs), lambda n: defs[n]['depends_on']):
    jobs = []
    for n in wave:
        d = defs[n]
        body = {k: d[k] for k in ('definition_name', 'definition_title', 'definition', 'natural_language_statement', 'source', 'tags', 'env')}
        jobs.append(('definitions', n, f"{n} ({len(d['definition'])} chars)",
                     lambda n=n, body=body: publish('definitions', n, '/submit-definition', body).get('definition_id', 'ok')))
    run_wave(jobs)

# 2. theorem statements: they import only definitions, so all can go in parallel
jobs = []
for t in man['theorems']:
    body = {k: t[k] for k in ('theorem_name', 'theorem_title', 'formal_statement', 'natural_language_statement', 'preamble', 'source', 'tags', 'env', 'private')}
    jobs.append(('theorems', t['theorem_name'], f"{t['theorem_name']}" + (' [target]' if t['is_target'] else ''),
                 lambda t=t, body=body: publish('theorems', t['theorem_name'], '/submit-problem', body)['theorem_id']))
run_wave(jobs)

# 3. solutions, in waves: a solution goes after the solutions of the theorems it imports
sols = {s['theorem_name']: s for s in man['solutions']}
for wave in waves(list(sols), lambda n: sols[n]['imports_theorems']):
    jobs = []
    for n in wave:
        s = sols[n]
        text = open(os.path.join(pkg, 'staged', s['file']), encoding='utf-8').read()
        jobs.append(('solutions', n, f"{s['file']}",
                     lambda s=s, text=text: verify(s['theorem_name'], {
                         'theorem_id': s.get('theorem_id') or theorem_id(s['theorem_name']), 'file': (os.path.basename(s['file']), text),
                         'proof_type': s['proof_type'], 'explanation': s['explanation']}).get('status')))
    run_wave(jobs)

print('dry run finished: nothing was sent' if not LIVE else 'upload finished')
