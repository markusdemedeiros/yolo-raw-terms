#!/usr/bin/env bash
# File route timings.  usage: run.sh <reps>
# No plugins: the files contain no tactics, so nothing of Yolo or the harness runs.
cd "$(dirname "$0")/../.."
S=bench/standalone; REPS=${1:-5}
mkdir -p $S/gen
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
    lake env lean $S/gen/$f.lean > $S/gen/$f.$r.out 2>&1; rc=$?
    e=$(date +%s.%N)
    echo "$f rep=$r rc=$rc wall_s=$(echo "$e - $s" | bc) $(grep -E 'took|axioms|error' $S/gen/$f.$r.out | grep -v 'imports .* from' | tr '\n' ';' | cut -c1-600)"
  done
done
