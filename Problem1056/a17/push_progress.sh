#!/bin/bash
# Commit and push this worker's progress files to main. Usage: ./push_progress.sh WORKER
set -u
W=$1
cd "$(dirname "$0")"
# a(17) candidates (18+ equal factorials) are kept private: moved to candidates_w$W.txt (gitignored), never committed.
C='count=(1[89]|[2-9][0-9])'
if [ -f "hits_w$W.txt" ] && grep -qE "$C" "hits_w$W.txt"; then
  grep -E "$C" "hits_w$W.txt" >> "candidates_w$W.txt"
  grep -vE "$C" "hits_w$W.txt" > "hits_w$W.tmp"; mv "hits_w$W.tmp" "hits_w$W.txt"
  echo "*** a(17) CANDIDATE kept local in candidates_w$W.txt (not pushed) ***"
fi
git add "done_w$W.txt" "hits_w$W.txt" || exit 1
git diff --cached --quiet && { echo "nothing new"; exit 0; }
blocks=$(wc -l < "done_w$W.txt"); last=$(tail -1 "done_w$W.txt" | cut -d' ' -f2)
git commit -q -m "a(17) worker $W: $blocks blocks, last block ends at $last" || exit 1
for i in 1 2 3 4 5; do
  git pull -q --rebase origin main && git push -q origin HEAD:main && { echo "pushed"; ./upgrade_binary.sh; exit 0; }
  sleep $((i * 10))
done
echo "push failed"; exit 1
