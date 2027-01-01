#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_joint.py
lake exe cache get || echo "Cache unavailable. Building dependencies from source."
lake build Submission
lake env lean Audit.lean
