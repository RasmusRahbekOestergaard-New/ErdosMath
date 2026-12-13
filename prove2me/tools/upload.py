#!/usr/bin/env python3
"""Upload a prepared package to Prove2Me, following Phase 7 of its full-project guide.

    upload.py <package_dir>            # dry run: prints what would be sent, sends nothing
    upload.py <package_dir> --live     # really uploads (needs PROVE2ME_API_KEY)

Order: definitions (dependencies first), then theorem statements (leaves first, targets included),
then solutions via /verify (leaves first). Every accepted item is recorded in
<package_dir>/upload_state.json, so an interrupted run can be restarted safely: items already
recorded are skipped. Uploaded items are immutable on the platform.

Before the first live run, check the request shapes against https://prove2.me/skill.md and
https://prove2.me/references/prove.md (they were written against skill.md v0.14.5), and confirm
GET /environments still lists the Mathlib revision in the manifest.
"""
import json, os, sys, time, urllib.request, urllib.parse, uuid

API = 'https://prove2.me/api/v1'
pkg = sys.argv[1]; LIVE = '--live' in sys.argv
man = json.load(open(os.path.join(pkg, 'upload_manifest.json')))
STATE = os.path.join(pkg, 'upload_state.json')
state = json.load(open(STATE)) if os.path.exists(STATE) else {'definitions': {}, 'theorems': {}, 'solutions': {}}
def save(): json.dump(state, open(STATE, 'w'), indent=1)

_token = {'value': None, 'at': 0}
def token():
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

def wait_job(job_id):
    while True:
        j = call('GET', f'/publish-jobs/{job_id}')
        st = j.get('status')
        if st == 'PUBLISHED': return j
        if st in ('FAILED', 'ERROR'): raise SystemExit(f'publish job {job_id} {st}: {json.dumps(j)[:2000]}')
        time.sleep(10)

def wait_verify(sid):
    while True:
        j = call('GET', '/verify?' + urllib.parse.urlencode({'submission_id': sid}))
        st = j.get('status')
        if st in ('ACCEPTED', 'SKETCH_ACCEPTED'): return j
        if st in ('CE', 'WA', 'SORRY', 'FAILED', 'ERROR'): raise SystemExit(f'submission {sid} {st}: {json.dumps(j)[:2000]}')
        time.sleep(15)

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
    state[kind][key] = fn(); save(); print(f'done {kind} {key} -> {state[kind][key]}')

# 1. definitions, dependencies first
done_defs, defs = set(), {d['definition_name']: d for d in man['definitions']}
def def_order(n, out):
    if n in out: return
    for d in defs[n]['depends_on']: def_order(d, out)
    out.append(n)
order = []
for n in defs: def_order(n, order)
for n in order:
    d = defs[n]
    body = {k: d[k] for k in ('definition_name', 'definition_title', 'definition', 'natural_language_statement', 'source', 'tags', 'env')}
    step('definitions', n, f"{n} ({len(d['definition'])} chars)",
         lambda body=body: wait_job(call('POST', '/submit-definition', body)['job_id']).get('definition_id', 'ok'))

# 2. theorem statements, leaves first (manifest order)
for t in man['theorems']:
    body = {k: t[k] for k in ('theorem_name', 'theorem_title', 'formal_statement', 'natural_language_statement', 'preamble', 'source', 'tags', 'env', 'private')}
    step('theorems', t['theorem_name'], f"{t['theorem_name']}" + (' [target]' if t['is_target'] else ''),
         lambda body=body: wait_job(call('POST', '/submit-problem', body)['job_id']).get('theorem_id'))

# 3. solutions, leaves first
for s in man['solutions']:
    text = open(os.path.join(pkg, 'staged', s['file']), encoding='utf-8').read()
    step('solutions', s['theorem_name'], f"{s['file']}",
         lambda s=s, text=text: wait_verify(call('POST', '/verify', form={
             'theorem_id': theorem_id(s['theorem_name']), 'file': (os.path.basename(s['file']), text),
             'proof_type': s['proof_type'], 'explanation': s['explanation']})['submission_id']).get('status'))

print('dry run finished: nothing was sent' if not LIVE else 'upload finished')
