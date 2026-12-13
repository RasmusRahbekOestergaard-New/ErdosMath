#!/bin/bash
# Usage: extract.sh <project_dir> <root module> <prefix list, e.g. "ThreePrimes, `ElliottHalberstam"> <out.jsonl>
set -e
here=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "$4")
tmp=$(mktemp --suffix=.lean -p "$1")
sed -e "s|ROOTIMPORT|$2|" -e "s|PREFIX|$3|" -e "s|OUTFILE|$out|" "$here/ExtractGraph.lean" > "$tmp"
(cd "$1" && ~/.elan/bin/lake env lean "$(basename "$tmp")") ; rc=$?
rm -f "$tmp"; exit $rc
