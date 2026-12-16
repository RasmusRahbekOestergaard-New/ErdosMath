# a(17) search plan (OEIS A060427: least prime with 18 equal factorials mod p)

a(16) = 169,916,011 (Paul Lee), so a(17) > 169,916,011. The search starts at 169,916,012.

## Blocks
Block k = [169916012 + 500000·k, 169916012 + 500000·(k+1)), k = 0, 1, 2, …, up to 2^30 (program limit).
With N workers, worker i (0 ≤ i < N) scans the blocks with k ≡ i (mod N), in increasing order.
All workers advance together, so the combined frontier (every prime below it is done) moves steadily.

Plan: N = 4 workers.
| Worker | Blocks | First block |
|---|---|---|
| 0 | k = 0, 4, 8, … | [169916012, 170416012) |
| 1 | k = 1, 5, 9, … | [170416012, 170916012) |
| 2 | k = 2, 6, 10, … | [170916012, 171416012) |
| 3 | k = 3, 7, 11, … | [171416012, 171916012) |

## Program
`../wilson/` (Wilson-symmetry version, about 1.7x faster than `../search/a060427_avx512.c` on AVX-512 IFMA).
It agrees exactly with the old program and with a second independent Wilson implementation on 11,270 primes
in [3·10^7, 3.02·10^7) and on all known record primes. `run_worker.sh` self-tests on a(15) and a(16) before starting.

## Files (one set per worker, so pushes never conflict)
- `done_w<i>.txt`: finished blocks of worker i
- `hits_w<i>.txt`: primes with 17 or more equal factorials found by worker i
- `python3 status.py` combines them: frontier and hits

## Expected time (random-factorials model, 4 workers with 4 AVX-512 cores each)
A block near 170M takes about 28 minutes on 4 cores and grows in proportion to p.
Median about 12 days, mean about 23 days; about 1 time in 5 a(17) lies above 2^30 and needs another program.
A prime with 18+ equal factorials is a(17) only when every block below it is done (check with status.py).

## As run (started 15 Dec 2026)
The four sessions were started as workers 1, 2, 3, 4 with N = 4. Worker 4 scans k = 4, 8, 12, … (the k ≡ 0 class
without k = 0), so block 0 = [169916012, 170416012) was scanned separately by the coordinating session
(`done_w0.txt`, no hits with 17+). Together they cover every block; `status.py` reads all `done_w*.txt` files.

## Restart (15 Dec 2026, 19:00 UTC): keep the sessions active
The first run made no progress: each worker session started `run_worker.sh` with `nohup` and went idle, and an idle
cloud container is paused, which killed the process (worker 1's container showed uptime 0 min after 4.5 hours).
Workers now run `./keepalive.sh W` as a tracked background task (2-hour timeout). It starts or restarts the worker,
pushes whenever a block finishes, and exits after about 115 minutes with a STATUS line; the session then starts it
again at once. As long as a keepalive task is running, the session counts as active and the scan continues.
`run_worker.sh` also accepts `BUDGET=seconds` (stop cleanly before a block that would not fit); not needed with keepalive.
