#!/usr/bin/env python3
"""Run benchmark files in fresh `lean` processes and collect the BENCH lines.

Usage: run.py <out.json> <reps> <native|interp> <file.lean> [<file.lean> ...]

Every file is run `reps` times, each in a new process.  For each (file, decl, metric) the JSON
keeps the list of per-process values (for metrics that are themselves sampled in-process, the
in-process median) and all error lines.
"""
import json, re, subprocess, sys, time, statistics, os
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = str(HERE.parent) + "/"   # stripped from messages so results hold no machine paths

def run_once(runner, f):
    t0 = time.monotonic()
    p = subprocess.run([str(HERE / runner), str(f)], capture_output=True, text=True)
    wall = time.monotonic() - t0
    vals, errs = {}, []
    for line in (p.stdout + p.stderr).splitlines():
        if line.startswith("BENCH\t"):
            parts = line.split("\t")
            decl, key, val = parts[1], parts[2], parts[3]
            try: v = int(val)
            except ValueError: v = val
            vals[f"{decl}|{key}"] = v
            for extra in parts[4:]:
                k2, v2 = extra.split("=")
                if k2 in ("min", "max"): vals[f"{decl}|{key}.{k2}"] = int(v2)
        elif "error" in line or "depends on axioms" in line:
            errs.append(line.replace(ROOT, "")[:300])
    return vals, errs, wall, p.returncode

def main():
    out = Path(sys.argv[1]); reps = int(sys.argv[2]); mode = sys.argv[3]
    runner = {"native": "lean_native.sh", "interp": "lean_interp.sh"}[mode]
    res = json.loads(out.read_text()) if out.exists() else {}
    for f in sys.argv[4:]:
        stem = Path(f).stem
        entry = {"values": {}, "notes": [], "walls": []}
        for r in range(reps):
            vals, errs, wall, rc = run_once(runner, Path(f).resolve())
            print(f"[{stem} {mode} rep {r+1}/{reps}] wall={wall:.1f}s rc={rc} metrics={len(vals)}", flush=True)
            entry["walls"].append(round(wall, 2))
            for k, v in vals.items(): entry["values"].setdefault(k, []).append(v)
            if r == 0: entry["notes"] = errs
        res[stem] = entry
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(res, indent=1))

if __name__ == "__main__":
    main()
