#!/usr/bin/env bash
# File route timings.  usage: bench/fileroute/run.sh <reps> <results-dir>
# Builds plain Lean files `theorem q.{u} : raw⟦ statement ⟧ := raw⟦ proof ⟧` from the dumped
# proof texts in bench/fileroute/dump/ and times them with `set_option profiler true`.
# No plugins: the files contain no tactics, so nothing of Yolo or the harness runs.
# Writes <results-dir>/fileroute/<file>.<rep>.out and <results-dir>/fileroute.log.
# To dump fresh proof texts, run a benchmark file with YOLO_RAW_DUMP=<dir> set.
cd "$(dirname "$0")/../.."
S=bench/fileroute; REPS=${1:-5}; RES=${2:?usage: run.sh <reps> <results-dir>}
mkdir -p $S/gen "$RES/fileroute"
for n in 80 160; do
  python3 $S/mk.py $S/dump/shuf_$n/B_RAW.q.raw   shuf $n $S/gen/raw_$n.lean
  python3 $S/mk.py $S/dump/shuf_$n/B_RAW2.q.raw2 shuf $n $S/gen/raw2_$n.lean
  python3 $S/mk.py $S/dump/shuf_$n/B_RAW2.q.raw2 shuf $n $S/gen/raw2_def_$n.lean --def-statement
done
python3 $S/mk.py $S/dump/shuf_80/B_RAW.q.raw   shuf 80 $S/gen/imports_raw.lean --imports-only
python3 $S/mk.py $S/dump/shuf_80/B_RAW2.q.raw2 shuf 80 $S/gen/imports_raw2.lean --imports-only
for f in imports_raw imports_raw2 raw_80 raw2_80 raw2_def_80 raw_160 raw2_160 raw2_def_160; do
  for r in $(seq $REPS); do
    s=$(date +%s.%N)
    lake env lean $S/gen/$f.lean > "$RES/fileroute/$f.$r.out" 2>&1; rc=$?
    e=$(date +%s.%N)
    echo "$f rep=$r rc=$rc wall_s=$(echo "$e - $s" | bc)" | tee -a "$RES/fileroute.log"
  done
done
