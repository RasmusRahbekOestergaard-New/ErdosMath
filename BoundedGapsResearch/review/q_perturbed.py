"""cert_q with deliberate mutations (to see what a k-misplacement would do) or a low frequency cut.
usage: q_perturbed.py mode data.tex sitedir k numax ; mode in none|gam|bgK"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'run', 'scripts'))
mode = sys.argv[1]
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'run', 'scripts', 'cert_q.py')).read()
if mode == 'gam':
    assert "gam = float((k - 1) * H0)" in src
    src = src.replace("gam = float((k - 1) * H0)", "gam = float(k * H0)")
elif mode == 'bgK':
    assert "        K = k - m\n" in src
    src = src.replace("        K = k - m\n", "        K = k - m - 1\n")
src = src.replace("os.path.dirname(os.path.abspath(__file__)), '..', 'data', f'cert_q_k{k}_nu{numax}.json'", "os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'), f'review_q_{k}_{numax}_%s.json'" % mode)
sys.argv = ['cert_q.py'] + sys.argv[2:]
exec(compile(src, 'cert_q_mut', 'exec'), {'__name__': '__main__', '__file__': os.path.join(os.path.dirname(os.path.abspath(__file__)), 'run', 'scripts', 'cert_q.py')})
