import sys, json, multiprocessing as mp
import search

def job(args):
    n, core, iters, seed = args
    B = search.cores()[core]
    if B.number_of_nodes() > 2 * n - 1:
        return (n, core, None)
    best = search.run(n, core, B, iters, seed)
    return (n, core, best)

if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]
    cs = sys.argv[2].split(',')
    iters = int(sys.argv[3]); seed = int(sys.argv[4])
    jobs = [(n, c, iters, seed) for n in ns for c in cs]
    with mp.Pool(4) as p:
        for n, core, best in p.imap_unordered(job, jobs):
            if best:
                print('RESULT', json.dumps({'n': n, 'core': core, 'edges': best[0],
                      'sizes': best[1], 'G': best[2]}), flush=True)
