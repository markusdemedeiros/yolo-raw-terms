#!/usr/bin/env python3
"""File route: turn a dumped raw proof text into a stand-alone Lean file

    theorem q.{u} : raw⟦ statement ⟧ := raw⟦ proof ⟧

with no tactic block at all.  The dump comes from `YOLO_RAW_DUMP=<dir>` (see RawEmit.lean).

Usage: mk.py <dump-file> <shuf> <n> <out.lean> [--def-statement]

Only the `shuf` family: atom i of the dump is the i-th atom of the left side, so the left side is
a0 ∗ … ∗ a(n-1) and the right side is the same shuffle that bench/gen.py uses.
"""
import random, sys
from pathlib import Path

dump = Path(sys.argv[1]); family = sys.argv[2]; n = int(sys.argv[3]); out = Path(sys.argv[4])
behind_def = "--def-statement" in sys.argv
assert family == "shuf"
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from gen import shuffled_sides
lhs, rhs = shuffled_sides(n)
pos = {h: i for i, h in enumerate(lhs)}
r_idx = [pos[h] for h in rhs]

text = dump.read_text()
aligned = dump.suffix == ".raw2"

def chain(ix):
    s = f"a{ix[-1]}"
    for i in reversed(ix[:-1]): s = f"($sep a{i} {s})"
    return s

binders = "(P : Type.{u}) (bi : (@Iris.BI.{u} P)) "
if not aligned: binders += "(aff : (@Iris.BI.BIAffine.{u} P bi)) "
binders += "(" + " ".join(f"a{i}" for i in range(n)) + " : P)"
stmt = (f"∀ {binders},\n  raw_let $B := (@Iris.BI.toBIBase.{{u}} P bi);\n"
        f"  raw_let $sep := (@Iris.BI.BIBase.sep.{{u}} P $B);\n"
        f"  (@Iris.BI.BIBase.Entails.{{u}} P $B {chain(list(range(n)))} {chain(r_idx)})")
imp = "SPLean.Bench.Aligned" if aligned else "SPLean.Extra.NWO_general"
src = [f"import {imp}", "set_option Elab.async false", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
if "--imports-only" not in sys.argv:
    src += ["set_option profiler true", "set_option profiler.threshold 0"]
    if behind_def:
        src += [f"def S.{{u}} : Prop := raw⟦ {stmt} ⟧", "", f"theorem q.{{u}} : S.{{u}} := raw⟦ {text} ⟧"]
    else:
        src += [f"theorem q.{{u}} : raw⟦ {stmt} ⟧ := raw⟦ {text} ⟧"]
    src += ["set_option profiler false", "#print axioms q"]
out.write_text("\n".join(src) + "\n")
