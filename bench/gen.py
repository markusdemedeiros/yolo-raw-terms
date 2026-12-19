#!/usr/bin/env python3
"""Generate benchmark files for the Yolo-on-Iris-Lean raw-term experiment.

Usage: gen.py <outdir> <family> <n> [--modes YO,PR,RAW,IPM] [--reps K]

Families
  shuf  : H_s(1) * ... * H_s(n) |- H_t(1) * ... * H_t(n), both sides shuffled with
          shuffled_sides(n) (seed 2026 + n, the convention of
          Yolo's own SPLean cancellation benchmark), atoms are variables H1..Hn : PROP.
  same  : P 0 * ... * P (n-1) |- P 0 * ... * P (n-1), with P : Nat -> PROP.
  rev   : P 0 * ... * P (n-1) |- P (n-1) * ... * P 0.
  rot   : P 0 * ... * P (n-1) |- P 1 * ... * P (n-1) * P 0  (same order, rotated by one; unlike
          `same` it is not closed by reflexivity).
  examples : the 15 example lemmas that ship with Yolo's Iris-Lean instance (n is ignored).

Every mode first proves a 2-atom warm-up theorem `w`, so that one-time costs (first use of a
tactic, lazily initialised state) are not charged to the measured theorem `q`.

Each theorem is emitted once per mode, in namespaces B_YO (Yolo, unverified), B_PR (Yolo proof
reconstruction = tactic-script replay), B_RAW (Yolo search + script compiled to raw-term text),
B_IPM (Iris-Lean proof mode: iintro + iframe).  `#raw_bench` then measures the resulting terms.
"""
import random, sys
from pathlib import Path

HEADER = """import SPLean.Bench.Aligned
open Iris.BI hiding sep Embed
open YoloBench
universe u
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unusedVariables false
"""

def stars(xs):
    """Join atoms with ∗, ten per line."""
    out = ""
    for i, x in enumerate(xs):
        if i:
            out += " ∗\n  " if i % 10 == 0 else " ∗ "
        out += x
    return out

def shuffled_sides(n):
    """Left and right atom orders for `shuf_n`: two independent shuffles of 1..n from one
    generator seeded with 2026 + n (left first).  Same convention as the cancellation goals of
    Yolo's own SPLean benchmark, so the goal family matches."""
    g = random.Random(2026 + n)
    sides = []
    for _ in ("left", "right"):
        order = list(range(1, n + 1))
        g.shuffle(order)
        sides.append(order)
    return sides

def statement(family, n):
    if family == "shuf":
        lhs, rhs = shuffled_sides(n)
        binders = "(" + " ".join(f"H{i}" for i in range(1, n + 1)) + " : PROP)"
        l = [f"H{i}" for i in lhs]; r = [f"H{i}" for i in rhs]
        names = [f"H{i}" for i in lhs]
    else:
        binders = "(P : Nat → PROP)"
        l = [f"P {i}" for i in range(n)]
        r = {"same": l, "rev": l[::-1], "rot": l[1:] + l[:1]}[family]
        names = [f"H{i}" for i in range(n)]
    sig = f"{{PROP : Type u}} [bi : Iris.BI PROP] [aff : BIAffine PROP] {binders} :\n  {stars(l)}\n  ⊢\n  {stars(r)}"
    return sig, names

def gen_examples(outdir, modes, reps):
    """Yolo's own Iris-Lean examples (the 15 lemmas at the end of NWO_general.lean)."""
    import re
    src = (Path(__file__).resolve().parent.parent / "SPLean/Extra/NWO_general.lean").read_text().split("\n")
    blocks = []; cur = None
    for l in src:
        m = re.match(r"^lemma (xsimp_example_\w+) (.*) := by\s*$", l)
        if m:
            cur = [m.group(1), m.group(2), []]; blocks.append(cur)
        elif cur is not None:
            if l.startswith("end ") or (l.strip() and not l.startswith(" ")): cur = None
            elif l.strip() and l.strip() not in ("test_mode_init_current_position", "xsimp'"):
                cur[2].append(l)
    out = [HEADER, "variable {PROP : Type u} [Iris.BI PROP] [BIAffine PROP]", ""]
    names = []
    for name, sig, tail in blocks:
        short = name.replace("xsimp_example_", "")
        names.append(short)
        for m in modes:
            if m == "PR": out.append("#copy_scripts B_YO B_PR")
            out.append(f"namespace B_{m}")
            if m == "YO":
                out += ["set_option hsimp.yolo true in", f"theorem {short} {sig} := by",
                        "  test_mode_init_current_position", '  timed "tactic_us" => xsimp\'']
            elif m == "PR":
                out += ["set_option hsimp.yolo false in", f"theorem {short} {sig} := by", '  timed "tactic_us" => xsimp\'']
            elif m == "RAW":
                out += [f"theorem {short} {sig} := by", '  timed "tactic_us" => yolo_raw']
            out += tail
            out.append(f"end B_{m}"); out.append("")
    for short in names:
        for m in modes:
            if m != "YO":
                out.append(f"#print axioms B_{m}.{short}")
                out.append(f"#raw_bench B_{m}.{short} {reps}")
    outdir.mkdir(parents=True, exist_ok=True)
    f = outdir / "examples.lean"
    f.write_text("\n".join(out) + "\n")
    print(f)

def main():
    outdir = Path(sys.argv[1]); family = sys.argv[2]; n = int(sys.argv[3])
    args = sys.argv[4:]
    modes = ["YO", "PR", "RAW"]; reps = 5
    i = 0
    while i < len(args):
        if args[i] == "--modes": modes = args[i + 1].split(","); i += 2
        elif args[i] == "--reps": reps = int(args[i + 1]); i += 2
        else: raise SystemExit(f"unknown arg {args[i]}")
    if family == "examples":
        return gen_examples(outdir, modes, reps)
    sig, names = statement(family, n)
    out = [HEADER]
    wsig = "{PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A"
    for m in modes:
        if m == "PR":
            out.append("#copy_scripts B_YO B_PR")
        out.append(f"namespace B_{m}")
        for thm, sg in (("w", wsig), ("q", sig)):
            if m == "YO":
                out += ["set_option hsimp.yolo true in", f"theorem {thm} {sg} := by",
                        "  test_mode_init_current_position", '  timed "tactic_us" => xsimp\'']
            elif m == "PR":
                out += ["set_option hsimp.yolo false in", f"theorem {thm} {sg} := by",
                        '  timed "tactic_us" => xsimp\'']
            elif m == "RAW":
                out += [f"theorem {thm} {sg} := by", '  timed "tactic_us" => yolo_raw']
            elif m == "RAW2":
                out += [f"theorem {thm} {sg} := by", '  timed "tactic_us" => yolo_raw2']
            elif m == "IPM":
                pat = ", ".join(names) if thm == "q" else "HA, HB"
                out += [f"theorem {thm} {sg} := by", f'  timed "tactic_us" => (iintro ⟨{pat}⟩; iframe)']
        out.append(f"end B_{m}")
        out.append("")
    for m in modes:
        if m != "YO":
            out.append(f"#print axioms B_{m}.q")
            out.append(f"#raw_bench B_{m}.q {reps}")
    outdir.mkdir(parents=True, exist_ok=True)
    f = outdir / f"{family}_{n}.lean"
    f.write_text("\n".join(out) + "\n")
    print(f)

if __name__ == "__main__":
    main()
