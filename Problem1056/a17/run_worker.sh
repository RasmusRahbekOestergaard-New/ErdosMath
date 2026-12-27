#!/bin/bash
# a(17) search worker (OEIS A060427: least prime with 18 equal factorials mod p).
# Usage: ./run_worker.sh WORKER NWORKERS
# Blocks: block k = [START + k*SEG, START + (k+1)*SEG), k = 0,1,2,...; worker i does the blocks with k % NWORKERS == i,
# in increasing order, so all workers advance together. Resumable: finished blocks are in done_w<i>.txt.
# Primes with 17 or more equal factorials go to hits_w<i>.txt. Uses the Wilson-symmetry program in ../wilson.
set -u
W=$1; N=$2
START=${START:-169916012}         # just above a(16) = 169916011
SEG=${SEG:-500000}
END=${END:-1073741823}          # program limit: p < 2^30
REPORT=17
BUDGET=${BUDGET:-0}               # seconds; 0 = run until done. With a budget, stop (exit 0) before a block
                                  # that would not finish in time, judged by the previous block's duration.
T0=$(date +%s); LAST=${FIRST_EST:-1800}   # first estimate: 30 min per block
cd "$(dirname "$0")"
BIN=../wilson/a060427
( cd ../wilson && make -s ) || exit 1       # (re)build if the source is newer; picks AVX-512 IFMA, FMA or portable code
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-$(nproc)}
# self-test on known terms before starting
$BIN 34614960 34614962 16 2>/dev/null | grep -q "p=34614961 count=16 value=33919633" || { echo "SELF-TEST a(15) FAILED"; exit 1; }
$BIN 169916010 169916012 17 2>/dev/null | grep -q "p=169916011 count=17 value=140320727" || { echo "SELF-TEST a(16) FAILED"; exit 1; }
DONE=done_w$W.txt; HITS=hits_w$W.txt
touch "$DONE" "$HITS"
k=$W
while :; do
  lo=$((START + k * SEG)); hi=$((lo + SEG)); [ $hi -gt $END ] && hi=$END
  [ $lo -ge $END ] && break
  if ! grep -qx "$lo $hi" "$DONE"; then
    now=$(date +%s)
    if [ "$BUDGET" -gt 0 ] && [ $((now - T0 + LAST * 11 / 10)) -gt "$BUDGET" ]; then
      echo "$(date -u '+%F %T') worker $W: time budget reached, stopping before [$lo, $hi). Run again to continue."
      exit 0
    fi
    echo "$(date -u '+%F %T') worker $W scanning [$lo, $hi)"
    out=$($BIN $lo $hi $REPORT 2>/dev/null); rc=$?
    if [ $rc -ne 0 ]; then echo "program failed (rc=$rc) on [$lo, $hi)"; exit 1; fi
    # 17-hits go to the (pushed) hits file; 18+ (a(17) candidates) only to the local, gitignored candidates file
    if [ -n "$out" ]; then
      echo "$out" | grep -vE "count=(1[89]|[2-9][0-9])" | tee -a "$HITS"
      echo "$out" | grep -E "count=(1[89]|[2-9][0-9])" | tee -a "candidates_w$W.txt"
    fi
    echo "$lo $hi" >> "$DONE"
    LAST=$(( $(date +%s) - now )); echo "$(date -u '+%F %T') worker $W done [$lo, $hi) in ${LAST}s"
    echo "$out" | grep -qE "count=(1[89]|[2-9][0-9])" && echo "*** 18+ equal factorials found: candidate for a(17) ***"
  fi
  k=$((k + N))
done
echo "worker $W finished all blocks below $END"
