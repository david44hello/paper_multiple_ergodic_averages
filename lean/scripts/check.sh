#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

if (( $# > 1 )); then
  echo 'Usage: ./scripts/check.sh [--test|--extra]' >&2
  exit 2
fi
case ${1-} in
  --test) exec python3 -B scripts/audit.py --scan ;;
  ''|--extra) ;;
  *) echo 'Usage: ./scripts/check.sh [--test|--extra]' >&2; exit 2 ;;
esac

sha256sum --check --strict FROZEN_STATEMENTS_SHA256SUMS
python3 -B scripts/audit.py --scan
export LEAN_ABORT_ON_PANIC=1
lake build Spatial Challenge Solution
python3 -B scripts/audit.py
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
run=$(mktemp -d .lake/comparator.XXXXXXXX)
echo "Comparator files in $run"
log="$run/check.log"
config=comparator.json
kernels=('Lean default')
if [[ ${1-} == --extra ]]; then
  # Supply the extra kernels explicitly so each con checker uses one worker.
  config="$run/extra.json"
  kernels+=(leanchecker-paranoid lean4lean nanoda con-leche con-ron)
  if [[ -n ${NANODA_BIN-} ]]; then
    kernels+=(nanoda0432)
  fi
  python3 - "$prefix/bin" > "$config" <<'PY'
import json
import os
from pathlib import Path
import sys

config = json.loads(Path("comparator.json").read_bytes())
env = ["env", f"PATH={sys.argv[1]}:/usr/bin:/bin"]
config["external_kernels"] = {
    "leanchecker-paranoid": [*env, "leanchecker-paranoid", "--from-export"],
    "lean4lean": [*env, "lean4lean", "--import"],
    "nanoda": ["nanoda_bin"],
    "con-leche": ["con-leche", "--jobs=1"],
    "con-ron": ["con-ron", "--jobs=1"],
}
if binary := os.environ.get("NANODA_BIN"):
    if not Path(binary).is_absolute() or not os.access(binary, os.X_OK):
        raise SystemExit("Set NANODA_BIN to an absolute executable path")
    config["external_kernels"]["nanoda0432"] = [binary]
json.dump(config, sys.stdout)
PY
fi
lake --no-cache comparator --config="$config" 2>&1 | tee "$log"
for kernel in "${kernels[@]}"; do
  if ! grep -Fxq "$kernel kernel accepts the solution" "$log"; then
    echo "Missing acceptance from $kernel in $log" >&2
    exit 1
  fi
done
if ! grep -q '^Your solution is okay!' "$log"; then
  echo "Missing Comparator acceptance in $log" >&2
  exit 1
fi
sha256sum --check --strict --status FROZEN_STATEMENTS_SHA256SUMS
