#!/usr/bin/env bash
set -euo pipefail
# The full spectral proof export exceeds the Linux 8 MiB main-stack default.
# This changes a resource limit, not the compared statements or kernel trust.
ulimit -s unlimited
cd "$(dirname "$0")/.."
mkdir -p verification .tmp .cache
export XDG_CACHE_HOME="$PWD/.cache"
export MATHLIB_CACHE_DIR="$PWD/.cache/mathlib"
export TMPDIR="$PWD/.tmp"
export RAYON_NUM_THREADS=8
prefix=$(lean --print-prefix)
python3 - "$prefix" <<'PY'
import json, pathlib, sys
root=pathlib.Path('.')
c=json.loads((root/'comparator.json').read_text())
if 'external_kernels' in c: raise SystemExit('submitted configuration must not choose external kernels')
c.pop('enable_nanoda',None)
c['external_kernels']={'nanoda':[sys.argv[1]+'/bin/nanoda_bin'],'con-ron':[sys.argv[1]+'/bin/con-ron']}
(root/'verification'/'comparator.local.json').write_text(json.dumps(c,indent=2)+'\n')
PY
lake comparator --config verification/comparator.local.json
