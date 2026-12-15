#!/bin/bash
# Cross-check search/ctjoin.c against search/coretail.c (run from Problem307/search after building both).
# For each j, the (L)-survivors of ctjoin (largest prime in (B1, B2]) must be exactly the survivors of
# coretail with B = B2 that are not survivors of coretail with B = B1.
# usage: ../scripts/validate_ctjoin.sh k X0 B1 B2 [THRESH]   (env LOOPMAX, BUF, GJ, GB passed to ctjoin;
#        JMAX = largest tail size to check, default 10)
k=$1; X0=$2; B1=$3; B2=$4; export THRESH=${5:-2}
D=$(mktemp -d); tot=0; bad=0
norm() { python3 -c "import sys; print('\\n'.join(sorted(' '.join(sorted(l.split()[1:], key=int)) for l in sys.stdin if l.startswith('SURV'))))" | sed '/^$/d'; }
for j in $(seq 1 ${JMAX:-10}); do
  env -u LOOPMAX -u BUF -u GJ -u GB ./coretail $k $X0 $B2 $j | grep SURV | norm > $D/big
  env -u LOOPMAX -u BUF -u GJ -u GB ./coretail $k $X0 $B1 $j | grep SURV | norm > $D/small
  comm -23 $D/big $D/small > $D/ref
  ./ctjoin $k $X0 $B1 $B2 $j > $D/out; grep SURV $D/out | norm > $D/mine
  n=$(wc -l < $D/ref); m=$(wc -l < $D/mine); dd=$(diff $D/ref $D/mine | grep -c '^[<>]')
  tot=$((tot + n)); bad=$((bad + dd))
  echo "j=$j expected $n ctjoin $m differing $dd | $(grep DONE $D/out | awk '{for(i=16;i<=NF;i++) printf "%s ", $i}')"
done
echo "k=$k X0=$X0 B1=$B1 B2=$B2 THRESH=$THRESH total expected survivors $tot, differing lines $bad"
rm -r $D
