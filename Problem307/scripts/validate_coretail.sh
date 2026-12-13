#!/bin/bash
# Cross-check search/coretail.c against search/bounded.c (run from Problem307/search after building both:
#   gcc -O3 -march=native -o bounded bounded.c && gcc -O3 -march=native -o coretail coretail.c).
# usage: ../scripts/validate_coretail.sh k X0 B [THRESH]
# Checks: (1) bounded(k, X0) + sum over j of coretail(k, X0, B, j) set counts = bounded(k, B) count;
#         (2) the (L)-survivor lists agree (as sets of sets).  Env GB / GB2 / PAIR are passed through.
k=$1; X0=$2; B=$3; export THRESH=${4:-2}
D=$(mktemp -d)
tot=$(./bounded $k $B count | awk '{print $11}')
sum=$(./bounded $k $X0 count | awk '{print $11}')
norm() { awk '{$1=""; print}' | while read -r l; do echo $l | tr ' ' '\n' | sort -n | paste -sd' '; done | sort; }
./bounded $k $B | grep SURV | norm > $D/ref
./bounded $k $X0 | grep SURV > $D/mine
for j in $(seq 1 15); do
  s=$(./coretail $k $X0 $B $j count | awk '/sets/{print $15}'); sum=$((sum + ${s:-0}))
  ./coretail $k $X0 $B $j | grep SURV >> $D/mine
done
norm < $D/mine > $D/mine2
echo "k=$k X0=$X0 B=$B THRESH=$THRESH count: bounded=$tot parts=$sum survivors: bounded=$(wc -l < $D/ref) coretail=$(wc -l < $D/mine2) differing lines=$(diff $D/ref $D/mine2 | grep -c '^[<>]')"
rm -r $D
