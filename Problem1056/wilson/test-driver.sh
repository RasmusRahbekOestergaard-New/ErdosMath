#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export STATE_DIR=$(mktemp -d)
trap 'rm -rf -- "$STATE_DIR"' EXIT
export TARGET=17 REPORT=16 OMP_NUM_THREADS=2
./run.sh 169916010 169916016 1 > "$STATE_DIR/one" 2> "$STATE_DIR/first"
./run.sh 169916010 169916016 1 > "$STATE_DIR/two" 2> "$STATE_DIR/second"
cmp "$STATE_DIR/one" "$STATE_DIR/two"
grep -qx 'p=169916011 count=17 value=140320727' "$STATE_DIR/one"
grep -q 'First hit' "$STATE_DIR/second"
if grep -q 'scanning' "$STATE_DIR/second"; then exit 1; fi
[[ -f $STATE_DIR/t17-r16/169916010-169916011.hits && ! -f $STATE_DIR/t17-r16/169916012-169916013.hits ]]
TARGET=18 ./run.sh 169916010 169916016 1 > "$STATE_DIR/three" 2> "$STATE_DIR/third"
cmp "$STATE_DIR/one" "$STATE_DIR/three"
grep -q 'Finished' "$STATE_DIR/third"
if ./run.sh 2 10 0 2>/dev/null; then exit 1; fi
echo 'Driver passed segment boundaries, restart, separate thresholds and invalid block size.'
