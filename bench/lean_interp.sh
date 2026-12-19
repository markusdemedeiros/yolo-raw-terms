#!/usr/bin/env bash
# usage: lean_interp.sh [lean args...] file.lean
# "As shipped": Yolo (and the harness) run in the interpreter, as in the artifact, whose lakefile
# does not precompile SPLean.  Iris-Lean, Qq and Batteries are native (Iris-Lean precompiles itself).
R="$(cd "$(dirname "$0")/.." && pwd)"
P="$R/.lake/packages"
cd "$R" && exec lake env lean \
  "--plugin=$P/Qq/.lake/build/lib/libQq_Qq.so" \
  "--plugin=$P/batteries/.lake/build/lib/libbatteries_Batteries.so" \
  "--plugin=$R/../iris-lean/Iris/.lake/build/lib/libiris_Iris.so" "$@"
