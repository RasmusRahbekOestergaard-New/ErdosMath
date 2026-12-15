#!/bin/bash
# Usage: exact_hk_table.sh KLO KHI  -- exact H(k) by exhaustive search (exact_hk.cpp).
# For each k, increases even d until an admissible k-tuple in [0,d] exists; every "NO" line is an
# exhaustive non-existence proof, so the first "YES" is exactly H(k).
set -e
here="$(cd "$(dirname "$0")" && pwd)"
bin="${TMPDIR:-/tmp}/exact_hk_bin"
g++ -O2 -o "$bin" "$here/exact_hk.cpp"
d=0
for k in $(seq $1 $2); do
  while true; do
    out=$("$bin" $k $d)
    echo "$out"
    if echo "$out" | grep -q "exists=YES"; then echo "H($k) = $d"; break; fi
    d=$((d+2))
  done
done
