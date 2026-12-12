# Searching for A060427(15) — Erdős Problem #1056, k = 15

Erdős Problem #1056 asks whether, for every k, there is a prime p and k consecutive integer
intervals each with product ≡ 1 (mod p). Equivalently: k + 1 values m in [1, p−1] with the same
m! mod p. OEIS A060427 lists the least such prime for each k; the known terms go up to
a(14) = 10,428,007. This program looks for **a(15)**: the least prime with 16 equal factorials.

## Build

Linux (gcc):

    gcc -O3 -march=native -fopenmp -o a060427 a060427.c

macOS: Apple's clang has no OpenMP. Install GCC with Homebrew (`brew install gcc`), then

    gcc-14 -O3 -march=native -fopenmp -o a060427 a060427.c

(use whichever `gcc-NN` Homebrew installed). On Apple Silicon, replace `-march=native` with
`-mcpu=native`.

## Check it works (a few seconds)

    ./a060427 10428007 10428008 1

must print `p=10428007 count=15 value=8978998` (the known a(14)).

## Run

    ./run.sh

This scans primes from 10,428,008 upward in segments of 1,000,000, using all cores. It is
resumable: stop it any time (Ctrl-C) and run `./run.sh` again; finished segments are listed in
`done.txt` and skipped. To stop the computer sleeping on macOS, run `caffeinate -i ./run.sh`.

Every prime with 15 or more equal factorials is appended to `results.txt` (15 is not new, but
it shows the search is working). A line with `count=16` or more is a prime with 16 equal
factorials: the first one, with every segment below it finished, is a(15).

## How long

Each prime p costs p steps. On a 4-core 2.1 GHz Xeon the program does about 1.5 ns per step
overall. A segment of 1,000,000 numbers holds about 60,000 primes, so the first segment takes
about 15–20 minutes, and later segments slow down roughly in proportion to p. A rough heuristic puts a(15) near 4 × 10⁷, which would take about 20 hours on that machine;
the true value could be well above or below that. A machine with more or faster cores is
proportionally quicker. The program handles p < 2^26 ≈ 6.7 × 10⁷.

## Verifying a hit

For a reported `p=… count=… value=V`, list the m with m! ≡ V (mod p), e.g. in Python:

    p, V = ..., ...
    f, ms = 1, []
    for m in range(1, p):
        f = f * m % p
        if f == V: ms.append(m)
    print(len(ms), ms)

Consecutive entries m_i < m_{i+1} give the intervals [m_i + 1, m_{i+1}], each with product
≡ 1 (mod p).
