#!/usr/bin/env bash
# Full measurement run.  usage: bench/run_all.sh <results-dir>
# Sequential on purpose (one lean process at a time).  Takes several hours; the n = 160 files
# alone take 2 to 4 minutes per process.  Check the machine is otherwise idle first.
cd "$(dirname "$0")/.."
RES=${1:?usage: run_all.sh <results-dir>}; mkdir -p "$RES"
uptime >> "$RES/run_all.log"
python3 bench/run.py "$RES/native_examples.json" 5 native bench/gen/examples.lean >> "$RES/run_all.log" 2>&1
for n in 10 40 80; do
  python3 bench/run.py "$RES/native_main.json" 5 native bench/gen/shuf_$n.lean bench/gen/rev_$n.lean bench/gen/rot_$n.lean bench/gen/same_$n.lean >> "$RES/run_all.log" 2>&1
done
for f in shuf rev rot same; do
  python3 bench/run.py "$RES/native_160_$f.json" 3 native bench/gen/${f}_160.lean >> "$RES/run_all.log" 2>&1
done
python3 bench/run.py "$RES/native_ipm.json" 3 native bench/gen_ipm/{shuf,rot}_{10,40,80}.lean >> "$RES/run_all.log" 2>&1
python3 bench/run.py "$RES/interp_main.json" 3 interp bench/gen_interp/shuf_{10,40,80}.lean bench/gen_interp/rot_80.lean >> "$RES/run_all.log" 2>&1
bench/fileroute/run.sh 3 "$RES" >> "$RES/run_all.log" 2>&1
uptime >> "$RES/run_all.log"
echo DONE >> "$RES/run_all.log"
