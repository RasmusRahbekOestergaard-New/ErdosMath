#!/bin/bash
# Keep a cloud worker session busy so its container is not paused, and push progress.
# Usage: ./keepalive.sh W [N]   (run it as a tracked background task with a 2-hour timeout; it exits after ~115 min)
# Starts run_worker.sh W N if it is not running, pushes whenever done_wW.txt grows, prints a status line at the end.
W=$1; N=${2:-4}
cd "$(dirname "$0")"
start_worker() { nohup ./run_worker.sh "$W" "$N" >> "worker$W.log" 2>&1 & sleep 5; }
pgrep -f "run_worker.sh $W $N" >/dev/null || { echo "starting worker $W"; start_worker; }
touch "done_w$W.txt"; seen=$(wc -l < "done_w$W.txt"); T0=$(date +%s)
while [ $(( $(date +%s) - T0 )) -lt 6900 ]; do
  sleep 60
  if ! pgrep -f "run_worker.sh $W $N" >/dev/null; then
    if tail -1 "worker$W.log" | grep -q "finished all blocks"; then echo "worker $W finished"; break; fi
    echo "$(date -u '+%T') worker $W was not running: restarting"; tail -2 "worker$W.log"; start_worker
  fi
  n=$(wc -l < "done_w$W.txt")
  if [ "$n" -gt "$seen" ]; then seen=$n; ./push_progress.sh "$W" >/dev/null 2>&1 || echo "push failed (will retry)"; fi
  grep -q "18+ equal" "worker$W.log" && { echo "*** CANDIDATE FOR a(17) (kept local, NOT pushed): $(cat candidates_w$W.txt 2>/dev/null) ***"; ./push_progress.sh "$W" >/dev/null 2>&1; break; }
done
echo "STATUS worker $W: $(wc -l < "done_w$W.txt") blocks done, last: $(tail -1 "done_w$W.txt"); 17-hits: $(wc -l < "hits_w$W.txt"); a(17) candidates (local only): $(cat candidates_w$W.txt 2>/dev/null | wc -l)"
tail -1 "hits_w$W.txt" 2>/dev/null
