#!/usr/bin/env bash
# Resumable search for OEIS A060427(16): the least prime p with 17 values m in [1, p-1]
# sharing the same m! mod p (Erdős Problem #1056, k = 16).
# Usage: ./run.sh [start] [end] [segment]
# Defaults: start just above a(15) = 34614961, end 1000000000 (program limit is 2^30).
# Progress is kept in done.txt; rerunning skips finished segments. Hits go to results.txt.
set -euo pipefail
cd "$(dirname "$0")"
START=${1:-34614962}; END=${2:-1000000000}; SEG=${3:-500000}
[ -x ./a060427 ] || { echo "Build first: see README.md"; exit 1; }
touch done.txt results.txt
lo=$START
while [ "$lo" -lt "$END" ]; do
  hi=$(( lo + SEG < END ? lo + SEG : END ))
  if grep -qx "$lo $hi" done.txt; then lo=$hi; continue; fi
  echo "$(date '+%F %T')  scanning [$lo, $hi) ..."
  ./a060427 "$lo" "$hi" 16 > seg.out 2> seg.err
  cat seg.out >> results.txt
  [ -s seg.out ] && cat seg.out
  echo "$lo $hi" >> done.txt
  if grep -q 'count=1[7-9]\|count=[2-9][0-9]' seg.out; then
    echo; echo "*** Found a prime with 17+ equal factorials (see results.txt). ***"
    echo "*** The smallest such prime in this run is a(16) if every segment below it is done. ***"
  fi
  lo=$hi
done
echo "Finished [$START, $END)."
