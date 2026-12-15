#!/bin/bash
# Commit and push this worker's progress files to main. Usage: ./push_progress.sh WORKER
set -u
W=$1
cd "$(dirname "$0")"
git add "done_w$W.txt" "hits_w$W.txt" || exit 1
git diff --cached --quiet && { echo "nothing new"; exit 0; }
blocks=$(wc -l < "done_w$W.txt"); last=$(tail -1 "done_w$W.txt" | cut -d' ' -f2)
git commit -q -m "a(17) worker $W: $blocks blocks, last block ends at $last" || exit 1
for i in 1 2 3 4 5; do
  git pull -q --rebase origin main && git push -q origin HEAD:main && { echo "pushed"; exit 0; }
  sleep $((i * 10))
done
echo "push failed"; exit 1
