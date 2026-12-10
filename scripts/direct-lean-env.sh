#!/usr/bin/env bash
# Source this from the project. It reuses the pinned Lake package builds;
# `lake build` is still the authoritative complete project build command.
ac_project_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
ac_toolchain_bin="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.35.0/bin"
if [[ "$(cat "$ac_project_root/lean-toolchain")" != 'leanprover/lean4:v4.35.0' ]]; then
  printf '%s\n' 'Unexpected Lean toolchain; refusing to set a different environment.' >&2
  return 1
fi
export PATH="$ac_toolchain_bin:$PATH"
export TMPDIR="$ac_project_root/.tmp"
export XDG_CACHE_HOME="$ac_project_root/.cache"
export MATHLIB_CACHE_DIR="$ac_project_root/.cache/mathlib"
export LEAN_PATH="$ac_project_root/.lake/build/lib/lean:$ac_project_root"
for ac_package_dir in "$ac_project_root"/.lake/packages/*; do
  if [[ -d "$ac_package_dir/.lake/build/lib/lean" ]]; then
    export LEAN_PATH="$LEAN_PATH:$ac_package_dir/.lake/build/lib/lean"
  fi
done
ulimit -n 65536
