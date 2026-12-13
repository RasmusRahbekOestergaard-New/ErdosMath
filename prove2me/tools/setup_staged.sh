#!/bin/bash
# Make <package>/staged a Lake project (same Lean and Mathlib as the platform). Usage: setup_staged.sh <package dir>
set -e
here=$(cd "$(dirname "$0")" && pwd); s="$1/staged"
cp "$here/../siegel-walfisz/staged/"{lakefile.toml,lean-toolchain,lake-manifest.json} "$s/"
mkdir -p "$s/.lake"; [ -e "$s/.lake/packages" ] || ln -s /home/user/erdosmath/ElliottHalberstam/.lake/packages "$s/.lake/packages"
