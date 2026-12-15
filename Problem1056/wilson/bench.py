"""Pass the original AVX-512 executable as argv[1]. Run on an idle host."""
import os, re, statistics, subprocess, sys, time
args = ['169916011', '169916411', '17']
env = dict(os.environ, OMP_NUM_THREADS='4', LC_ALL='C')
runs = {'original':[], 'Wilson':[]}
expected = ['p=169916011 count=17 value=140320727']
print('Four threads, CLI arguments', *args)
for i in range(3):
    for name in list(runs)[::1 if i%2==0 else -1]:
        binary = sys.argv[1] if name == 'original' else './a060427'
        start = time.perf_counter()
        proc = subprocess.run([binary, *args], env=env, capture_output=True, text=True, check=True)
        end = time.perf_counter()
        if sorted(proc.stdout.splitlines()) != expected or 'primes=23 ' not in proc.stderr:
            raise RuntimeError([proc.stdout,proc.stderr])
        ns = float(re.search(r'ns/step[^=]*=([0-9.]+)',proc.stderr)[1])
        runs[name].append((ns, end-start))
        print(name,proc.stderr.strip(), 'wall=%.4f'%(end-start), flush=True)
print('All outputs match:',*expected)
for j, label in enumerate(['scan (ns per full-range index)','wall (s)']):
    a,b = [statistics.median(v[j] for v in x) for x in runs.values()]
    print('Median %s: original %.4f, Wilson %.4f, speedup %.2fx' % (label,a,b,a/b))
