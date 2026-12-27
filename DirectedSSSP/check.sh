#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p Frontier
for file in Spec CostModel; do
  curl --retry 4 -fsSL "https://raw.githubusercontent.com/bigospeedrun/c-hd-proof/98c53accb47a505482a1781597ae14bf67e81cec/formal/lean/Frontier/$file.lean" -o "Frontier/$file.lean"
done
lake exe cache get
lake build Submission
for file in rows/*.lean; do
  echo "Checking $file"
  { cat "$file"; echo '#print axioms Race.bound'; } | lake env lean -DautoImplicit=false --stdin
done
