#!/usr/bin/env bash
# ./run.sh [start [exclusive-end [block-size]]]
set -euo pipefail
cd "$(dirname "$0")"
(( $# <= 3 )) || { echo "Usage: ./run.sh [start [end [block-size]]]" >&2; exit 2; }
start=${1-169916011}
end=${2-1073741824}
block=${3-5000}
target=${TARGET-18}
report=${REPORT-$target}
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
for n in "$start" "$end" "$block" "$target" "$report"; do
  [[ $n =~ ^(0|[1-9][0-9]{0,9})$ ]] && (( n<=1073741824 )) || { echo "Invalid integer $n" >&2; exit 2; }
done
(( start<end && block>0 && report>0 && report<=target )) || { echo 'Need start < end, block-size > 0 and 1 <= REPORT <= TARGET' >&2; exit 2; }
[[ -x ./a060427 ]] || { echo 'Run make first' >&2; exit 1; }
dir="${STATE_DIR:-state}/t$target-r$report"
mkdir -p -- "$dir"
tmp=""
trap 'rm -f -- "$tmp"' EXIT
for ((lo=start; lo<end; lo=hi)); do
    hi=$((lo+block < end ? lo+block : end))
    result="$dir/$lo-$hi.hits"
    if [[ ! -f $result ]]; then
        printf '%s scanning [%d,%d)\n' "$(date '+%F %T')" "$lo" "$hi" >&2
        tmp=$(mktemp "$dir/.partial.XXXXXXXX")
        ./a060427 "$lo" "$hi" "$report" | LC_ALL=C sort -t= -k2,2n > "$tmp"
        mv -- "$tmp" "$result"
    fi
    if [[ -s $result ]]; then
        cat -- "$result"
        first=$(awk -v t="$target" -F'[ =]' '$4>=t {print $2;exit}' "$result")
        if [[ -n $first ]]; then
            echo "First hit in [$start,$end) with at least $target equal factorials is p=$first" >&2
            exit 0
        fi
    fi
done
echo "Finished [$start,$end) without a hit at threshold $target." >&2
