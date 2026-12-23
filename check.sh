#!/bin/sh
set -eu
python3 audit.py
python3 extract.py
lean -DautoImplicit=false CheckNumbers.lean
lean CheckCones.lean
lean CheckTree.lean
