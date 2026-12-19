#!/usr/bin/env bash
# Full measurement run.  Sequential on purpose (one lean process at a time).
cd "$(dirname "$0")/.."
RES=../results
uptime > $RES/run_all.log
python3 bench/run.py $RES/native_examples.json 5 native bench/gen/examples.lean >> $RES/run_all.log 2>&1
for n in 10 40 80 160; do
  python3 bench/run.py $RES/native_main.json 5 native bench/gen/shuf_$n.lean bench/gen/rev_$n.lean bench/gen/rot_$n.lean bench/gen/same_$n.lean >> $RES/run_all.log 2>&1
done
for n in 10 40 80 160; do
  python3 bench/run.py $RES/native_ipm.json 3 native bench/gen_ipm/shuf_$n.lean bench/gen_ipm/rev_$n.lean bench/gen_ipm/rot_$n.lean bench/gen_ipm/same_$n.lean >> $RES/run_all.log 2>&1
done
for n in 10 40 80 160; do
  python3 bench/run.py $RES/interp_main.json 3 interp bench/gen_interp/shuf_$n.lean bench/gen_interp/rev_$n.lean bench/gen_interp/rot_$n.lean >> $RES/run_all.log 2>&1
done
uptime >> $RES/run_all.log
echo DONE >> $RES/run_all.log
