#!/usr/bin/env bash
# Regenerate every benchmark input file.  The committed files in gen/, gen_ipm/ and gen_interp/
# are exactly what these commands produce (checked byte for byte).
cd "$(dirname "$0")"
for f in shuf rev rot same; do
  for n in 10 40 80 160; do
    r=5; [ $n = 160 ] && r=3
    python3 gen.py gen        $f $n --modes YO,PR,RAW,RAW2 --reps $r
    python3 gen.py gen_ipm    $f $n --modes IPM --reps 3
    python3 gen.py gen_interp $f $n --modes YO,PR --reps 3
  done
done
python3 gen.py gen examples 0 --modes YO,PR,RAW --reps 9
