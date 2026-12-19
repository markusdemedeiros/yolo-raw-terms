#!/usr/bin/env bash
# usage: lean_native.sh [lean args...] file.lean
# Runs `lean` on a benchmark file the way `lake lean` does (all tactic code native: every
# dependency's shared library is loaded as a plugin), but without Lake's per-call build check.
R="$(cd "$(dirname "$0")/.." && pwd)"
P="$R/.lake/packages"
PLUGINS=(
  "$P/Qq/.lake/build/lib/libQq_Qq.so"
  "$P/batteries/.lake/build/lib/libbatteries_Batteries.so"
  "$R/../iris-lean/Iris/.lake/build/lib/libiris_Iris.so"
  "$P/importGraph/.lake/build/lib/libimportGraph_ImportGraph.so"
  "$P/aesop/.lake/build/lib/libaesop_Aesop.so"
  "$P/proofwidgets/.lake/build/lib/libproofwidgets_ProofWidgets.so"
  "$P/plausible/.lake/build/lib/libplausible_Plausible.so"
  "$P/LeanSearchClient/.lake/build/lib/libLeanSearchClient_LeanSearchClient.so"
  "$P/mathlib/.lake/build/lib/libmathlib_Mathlib.so"
  "$R/vendor/lean-ssr/.lake/build/lib/libssreflect_Ssreflect.so"
  "$R/.lake/build/lib/lean/splean_SPLean_Common_Util.so"
  "$R/.lake/build/lib/lean/splean_SPLean_Extra_NWO__general.so"
  "$R/.lake/build/lib/lean/splean_SPLean_Bench_Harness.so"
  "$R/.lake/build/lib/lean/splean_SPLean_Bench_RawEmit.so"
  "$R/.lake/build/lib/lean/splean_SPLean_Bench_Aligned.so"
)
ARGS=()
for p in "${PLUGINS[@]}"; do ARGS+=("--plugin=$p"); done
cd "$R" && exec lake env lean "${ARGS[@]}" "$@"
