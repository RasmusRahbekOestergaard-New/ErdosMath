# Wilson symmetry search for Erdős problem 1056 and OEIS A060427

This standalone version leaves the original program, results, and checkpoints alone.
It searches for a prime with at least 18 equal factorials, giving 17 consecutive
intervals with product 1 modulo that prime. It does not establish a(17).

## Run on Linux

Use GCC with OpenMP and 128-bit integer support, GNU Make, Bash, and Python 3 for tests.

```sh
make
make test
OMP_NUM_THREADS=4 ./run.sh
```

The driver scans [169916011, 1073741824) in blocks of 5000 and stops after the
first block with a hit. It includes the start prime to allow for adjacent terms
being equal. This lower limit uses the supplied a(16) value. A search from a
chosen starting point only establishes minimality within the completed range.
The full default range is a long computation. Try this short run first.

```sh
./a060427 169916011 169916012 17
# p=169916011 count=17 value=140320727
./run.sh 169916011 169916411 100
```

The direct command takes lo, exclusive hi, and a positive reporting threshold.
It prints the maximum count and smallest maximizing residue for each qualifying
prime, in worker completion order. Timing goes to stderr. Set PROF=1 for details.
For a lower target or extra side data, specify TARGET and REPORT with REPORT <= TARGET.

```sh
TARGET=17 REPORT=16 ./run.sh 122614962 169916012 5000
REPORT=16 ./run.sh 169916011 170000000 5000 > hits.txt
```

Restart with the same arguments to reuse completed blocks. Each completed
block has an atomically renamed file under state/t18-r18/ by default. An empty
file is a completed block with no reported hits. Interrupted blocks are rerun.
The driver prints all selected hits in prime order, including cached hits, so
redirect with > on restart. A different block size can cause rescanning.
Set STATE_DIR to an absolute directory to change the storage location.
Keep these files separate from the old done.txt and results.txt.

## Why the shortcut works

For odd prime p put h=(p-1)/2. Count m! for indices 1 through h inclusive,
separating even E(r) and odd O(r) indices for each residue r. Splitting
(p-1)! at p-1-m and applying Wilson's theorem gives

    m! (p-1-m)! = (-1)^(m+1) mod p.

An odd index reflects to the inverse residue and an even index to the
negative inverse. Write s for the inverse of r modulo p and H(r)=E(r)+O(r).
The exact count for indices 1 through p-1 is

    C(r) = H(r) + O(s) + E(p-s) + [r=p-1] - [r=h! mod p].

The endpoint (p-1)! has no partner in the scan. The middle index is its
own partner and must only be counted once. The program always checks p-1.
For any other r, if all three H values at r, s and p-s are <= 5, then
C(r) <= 15. To find every count >= 18, it therefore suffices to visit each
bin b with H(b) >= 6 and evaluate b, its inverse and its negative inverse.
This is a necessary-condition filter. Each candidate gets the full formula.
At lower thresholds the program repeats with smaller cutoffs until the
bound excludes any unvisited result that could matter, including ties.

## Implementation and checks

* Build on the machine that runs the search. The native build selects AVX-512
  IFMA, AVX-512 FMA or portable integer arithmetic at compile time. Do not use
  fast-math. The FMA version uses a rounded quotient and a fused product-error
  correction. Below 2^30 the quotient estimate differs by much less than 1/2
  from the exact quotient before rounding, so the signed remainder has magnitude
  below p. The small integer corrections are exactly representable in binary64.
* The vector engines compute products of disjoint segments of the first half,
  then emit that half in parallel lanes. They check segment endpoints and the
  square of h! modulo p. The prime sieve only covers the current block.
* Each worker reserves about 1.13 times the largest prime in bytes, about
  193 MB per worker near the default start. For an overflowing bucket or packed
  parity counter, the exact fallback needs up to an additional 4p bytes per
  affected worker. A byte counter wrap loses 256 from the sum and triggers the
  same fallback. Reduce OMP_NUM_THREADS if memory is tight.
* For extra tests, run the commands below. The large check needs about
  1.25 GB of available memory. The reference program accepts known prime inputs
  and counts all factorials directly with checked byte counters.

```sh
make portable fma reference
python3 test.py ./portable
python3 test.py ./fma
python3 test.py ./a060427 --large
bash test-driver.sh
./reference 10428007 34614961 169916011 1073741789
```

## Benchmark

To reproduce, compile the supplied original a060427_avx512.c with
gcc -O3 -march=native -fopenmp -DNV=8 -DSHIFT=16 -DBIGP and run
`python3 bench.py /path/to/original-binary` from this folder. See benchmark.txt
for three runs of each version on 23 primes. The scan comparison uses each
program's time per full-range index, excluding prime sieving. The original
normalizes by p and the new version by p-1, a relative difference below
one part in 100 million here. Wall time includes startup and prime sieving.
Short blocks benefit disproportionately from the new sieve. Performance
depends on CPU, memory, worker count, block size and prime size.

See verification.txt for the independent checks on this build.

The first 5000-number block [169916011,169921011) was tested with report 18.
No prime qualified. The package ships without checkpoints so the default run
will repeat that block. To continue from the end of the tested block, use
`OMP_NUM_THREADS=4 ./run.sh 169921011`.
