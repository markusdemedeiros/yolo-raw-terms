# Rerun, 2026-12-19

Two interleaved runs of the headline goal `shuf_80`, 5 fresh processes per build, alternating:

- `original_build/`: the build the original numbers came from (with Mathlib), run read-only.
- `package_build/`: this package's build (no Mathlib).

| run | load average (1 min) during the run | folder |
|---|---|---|
| run 1 | 2.8 to 5.6 (other agents compiling Lean on the same 16-core machine) | `ab-shuf_80-run1/` |
| run 2 | 1.6 to 2.2 (one other `lean` process besides ours) | `ab-shuf_80-run2/` |

Neither run is as quiet as the original measurement (one process at a time, load near 1).
`load.log` in each folder has the load at the start of every process.
Tables: `TABLES.md` in each build folder (`python3 bench/report.py <folder>`).

`equivalence/`: one process per file over all n ≤ 80 goals, Yolo's 15 examples and four proof
mode goals, in this package's build, during run-1-level load. Use it for
`bench/compare_deterministic.py results/original results/rerun-2026-12-19/equivalence` (all
timing-independent values identical), not for timings.

`clean-clone/`: the headline goal in a fresh clone of this repository built from scratch (see the
"Reproduction record" in the top-level README); load average 4.3 to 4.8.

`fileroute-smoke/`: one run of `bench/fileroute/run.sh 1` in this package's build (no Mathlib),
to check the script works; one process per file, machine loaded.  Without Mathlib the
imports-only file takes 1.3 s instead of 2.5 s.
