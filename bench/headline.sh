#!/usr/bin/env bash
# The headline measurement only: shuf_80 in 5 fresh processes, then the headline table.
# usage: bench/headline.sh <results-dir> [reps]
cd "$(dirname "$0")/.."
RES=${1:?usage: headline.sh <results-dir> [reps]}; REPS=${2:-5}; mkdir -p "$RES"
{ date -u; uptime; } >> "$RES/load.log"
python3 bench/run.py "$RES/native_main.json" "$REPS" native bench/gen/shuf_80.lean
{ date -u; uptime; } >> "$RES/load.log"
python3 bench/report.py "$RES" headline
