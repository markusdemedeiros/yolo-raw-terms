> [!WARNING]
> This repo is fully AI-generated. I am publicising it in order to share the experiment itself, but I do not make any claims abou the results. 


# Yolo + raw terms: checking Yolo's separation-logic proofs without tactic replay

**Result.** [Yolo](https://github.com/verse-lab/yolo) proves separation-logic entailments in Lean
by running a fast unverified search, recording a tactic script, and replaying that script to get a
checked proof. Lean v4.38.0-rc1 adds *raw terms*, a fully explicit term syntax that Lean reads
straight into a kernel term with no elaboration. We compile Yolo's recorded script to raw-term
text instead of replaying it. On Yolo's Iris-Lean instance, for a shuffled 80-atom goal, the cost
of getting a kernel-checked proof after the search drops from **897 ms to 100 ms** with Yolo's own
lemmas, and to **36 ms** with lemmas shaped for the kernel. The elaborator part drops from 795 ms
to 7.6 ms; the kernel is then the main remaining cost.

**Closest work: Yolo's own next version.** The authors came to the same conclusion before us: on the
[`jar-extension`](https://github.com/verse-lab/yolo) branch of their repository, Yolo no longer replays tactics but builds the proof
term directly, inside Lean, for their own logic SPLean. Their files report 17.6 s for replay against 1.0 s for direct terms on
`cancel800`; we quote these numbers and did not rerun them. The idea behind our kernel-shaped lemmas (RAW2) comes from the kernel-cost
study on that branch. The branch goes further than we do: it can keep the cancelled atoms in a balanced tree, so that one cancellation
costs the kernel O(log n) and not O(n). That is the mend that our RAW2 lacks on reversed goals. It also verifies whole programs, ported
from Sisyphus. What this package adds is small: the same step for Yolo's Iris-Lean instance, by way of raw term text, and its
measurements. We read commit `a7a5186` of 1 December 2026, still the newest on 23 December; it has no Iris-Lean code.

**What it covers.** Goals made of `∗` and `emp`: 11 of Yolo's 15 Iris-Lean examples. The four with wands are rejected.

Goal `shuf_80` (`H₁ ∗ … ∗ H₈₀ ⊢` a permutation, both sides shuffled), native code, median of
5 fresh `lean` processes, one process at a time on a quiet machine:

| path | after-search cost | of which kernel | end to end | against unverified Yolo (12.0 ms) |
|---|---:|---:|---:|---:|
| Yolo replay (tactic script through the elaborator) | 897 ms | 102 ms | 909 ms | 76× |
| floor: raw text of the replayed proof, parse + kernel | 110 ms | 102 ms | – | – |
| **RAW**: script → raw text, Yolo's lemmas | 100 ms | 92.7 ms | 110 ms | 9.1× |
| **RAW2**: script → raw text, kernel-aligned lemmas | 36 ms | 16.1 ms | 46 ms | 3.8× |

- **Raw terms remove 99% of the elaborator replay** (795 ms → 7.6 ms) and 89% of the whole
  reconstruction cost. The rest is kernel time, which raw terms do not change.
- **A proof shape made for the kernel removes 96%** at n = 80, and up to 99.7% on goals where
  Yolo's index-based lemmas are at their worst (`rot_160` †: 4.49 s → 13 ms).
- At n = 160 (`shuf`, † loaded machine): 2.98 s → 399 ms (RAW) → 162 ms (RAW2).
- **RAW2 is not always better.** On reversed goals the RAW2 chain shape is quadratic and RAW2 loses to
  RAW (`rev_160` †: 362 ms against 48 ms).
- **This is a small extension of Yolo**, not a new prover. The search is Yolo's, unchanged; only
  the step after it differs.

† marks numbers measured on a loaded machine (see [Caveats](#caveats)).
"End to end" is search plus reconstruction. "After-search cost" is everything needed to get a
kernel-checked proof once the search is done: for replay, replay tactic time plus kernel time; for
RAW and RAW2, emit text + parse + instantiate + kernel.
The 9.1× in the RAW row is computed from unrounded medians; earlier write-ups that divided the
rounded numbers said 9.2×.

**Rerun (2026-12-19).** The headline goal, measured again in this package's own build and in the
original build, interleaved, in two runs. The machine was shared, so neither run is quiet:

| path | original (quiet) | run 1, original build | run 1, this package | run 2, original build | run 2, this package |
|---|---:|---:|---:|---:|---:|
| load average during the run | ≈ 1 | 2.8–5.6 | 2.8–5.6 | 1.6–2.2 | 1.6–2.2 |
| Yolo replay, after-search cost | 897 ms | 880 ms | 886 ms | 874 ms | 886 ms |
| RAW, after-search cost | 100 ms | 101 ms | 101 ms | 101 ms | 100 ms |
| RAW2, after-search cost | 35.9 ms | 35.3 ms | 36.0 ms | 35.9 ms | 34.5 ms |
| unverified Yolo (YO) | 12.0 ms | 11.3 ms | 11.5 ms | 11.4 ms | 11.4 ms |

Every rerun after-search cost is within 4% of the original; unverified Yolo ran 4 to 6% faster. The table above keeps the original numbers. Data:
[`results/rerun-2026-12-19/`](results/rerun-2026-12-19/).

## Background

### Yolo

Yolo is the tactic from *Lazy Proof Automation for Separation Logic* by Valentin Mikhalchuk,
Vladimir Gladshtein and Ilya Sergey (ITP 2026). For a goal `Q ⊢ R` it:

1. reads `Q` and `R` into a small syntax tree and runs a fast cancellation search over it, with no
   proof terms built (`hMain`);
2. records each search step as a line of a tactic script, for example
   `apply process_cancel_right_ 7 ; my_simp`;
3. in unverified mode, closes the goal with `sorry`; in reconstruction mode, replays the script
   through Lean's elaborator to get a real proof.

The paper evaluates Yolo on SPLean. The paper artifact also ships an instance for
[Iris-Lean](https://github.com/leanprover-community/iris-lean), which this package uses.

### Raw terms

Lean v4.38.0-rc1 adds raw terms ([lean4 PR #16919](https://github.com/leanprover/lean4/pull/16919),
module `Lean.Elab.RawTerm`). `raw⟦ … ⟧` holds fully explicit term text: every constant with its
universe levels, every argument, no notation, no implicit arguments, no unification.
`RawTerm.parse` turns that text straight into an `Expr`. `raw_let $x := …;` names a subterm once
so the text, and the parsed term, can share it.

### What we did

- **Port.** Yolo's Iris-Lean instance (one file, `NWO_general.lean`, 2,335 lines) from Lean
  v4.26.0 to v4.38.0-rc1 and Iris-Lean `v4.38-rc1`. The changes are small renames plus one
  `rw` → `rewrite` (see [Caveats](#caveats)); [`NOTICE.md`](NOTICE.md) lists all of them.
- **RAW** (`yolo_raw`, [`SPLean/Bench/RawEmit.lean`](SPLean/Bench/RawEmit.lean)). Runs Yolo's
  search, reads its script and compiles it to raw text that applies **Yolo's own lemmas**, with no
  elaborator: one `raw_let` per list cell and per lemma application. Then `RawTerm.parse`,
  instantiate, assign.
- **RAW2** (`yolo_raw2`, [`SPLean/Bench/Aligned.lean`](SPLean/Bench/Aligned.lean)). Same search,
  same script, different proof shape: four small lemmas (`al_refl`, `al_swap`, `al_lift`,
  `al_cancel`) whose premises match the plugged-in proofs syntactically, so the kernel never
  evaluates a list function. Yolo's lemmas state each cancellation with `l[j]?` and
  `l.eraseIdx j`, which the kernel has to compute. This follows an observation from the Yolo
  authors' own kernel-cost study on their `jar-extension` branch (SPLean); RAW2 applies it to
  Iris-Lean. RAW2 needs only `BI`, not `BIAffine`.
- **Harness** ([`SPLean/Bench/Harness.lean`](SPLean/Bench/Harness.lean)). Wall-clock timers around
  tactic blocks and around the kernel, term-size statistics, and `#raw_bench`, which prints each
  finished proof as raw text, parses it back and kernel-checks it in five declaration forms.

## What we learned about Yolo's Iris-Lean instance

These notes describe what the artifact contains, checked in its source. They correct assumptions
we held before reading it, and are not criticisms: the paper's evaluation is about SPLean and says
so.

1. **The Iris-Lean instance is in the Zenodo artifact only**
   (`YOLO/case-studies/iris-lean/SPLean/Extra/NWO_general.lean`). The GitHub repository holds the
   SPLean instance.
2. **There was no Iris-Lean baseline to reproduce.** The artifact README states that all
   experiments use the SPLean instance. The Iris-Lean case study ships 15 examples and no timings
   or scaling goals, so every Iris-Lean number here is new.
3. **The shipped Iris-Lean examples run in unverified mode** (`hsimp.yolo true`), so its build
   reports 15 `sorry` warnings. After the port, all 15 also replay successfully in reconstruction
   mode (proof terms with no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`).
4. **Reconstruction needs the script from the same Lean process.** The script lives in a
   process-wide `IO.Ref`; the harness's `#copy_scripts` hands it from the unverified copy of a
   theorem to the reconstruction copy.
5. **The Iris-Lean instance needs `[BIAffine PROP]`.** All its reconstruction lemmas assume an
   affine BI.
6. **The artifact runs Yolo in the interpreter** (its lakefile does not precompile). We run it
   native. Interpreted, the search is about 2× slower and replay about 1.15× slower († rows);
   replay is Lean's own elaborator, native either way, so the interpreter does not explain the
   replay cost.

## Caveats

- **Loaded-machine rows (†).** The headline rows (`shuf_80`), the n = 10 and n = 40 rows and
  Yolo's examples ran one `lean` process at a time with a load average near 1. These ran later
  with up to eight benchmark processes at once and other experiments on the same machine, and are
  marked †: every n = 160 row; `rev_80`, `rot_80`, `same_80`; all Iris-Lean proof mode rows; all
  interpreted rows; all file-route rows. Treat † numbers as upper bounds with a wider error. One
  quiet smoke run of `shuf_160` gave replay 2.34 s and kernel 390 ms against 2.58 s and 401 ms †.
- **Few processes at n = 160:** 3 per goal (5 elsewhere).
- **Coverage.** The raw compilers handle `∗` and `emp` only. RAW handles 11 of Yolo's 15 Iris-Lean
  examples and rejects the four with wands. RAW2 handles only goals that Yolo closes completely
  (`a₁ ∗ … ∗ aₙ ⊢` a permutation of them) and was not run on the examples.
- **The search is unchanged.** Both raw paths run Yolo's `hMain` and read its `Syntax` script.
  On `rot` and `same`, the search becomes the largest part of the RAW2 pipeline (206 ms of 219 ms
  at `rot_160` †).
- **One port change affects results.** In this Iris-Lean version `Entails.rfl` is tagged
  `@[refl]`, so `rw` in Yolo's `sep_norm` closed reflexive goals by itself and the next replay step
  failed. This broke the `refl` example and the whole `same` family in replay mode. We changed
  `rw` to `rewrite`. We believe the original toolchain did not have this problem, but could not
  build it to check.
- **RAW2 loses on reversed goals** (`rev`): its text is quadratic there (1.5 MB at `rev_160`). A
  balanced tree, as on Yolo's `jar-extension` branch, should fix this; we did not build it.
- **Theorem vs definition.** RAW2 terms check about 45% slower as `theorem` than as `def`;
  putting the statement behind a `def` does not change that. Replay and RAW terms show no gap.
  Our explanation (re-sharing in `add_theorem`) is a guess; we did not profile the kernel.
- **Why Yolo's lemmas are slow in the kernel** (evaluating `List.eraseIdx`, `l[j]?` and Yolo's
  recursive `sep`) is an inference from RAW2 being 6 to 220 times cheaper in the kernel; we did
  not profile it either.
- **`raw_let` sharing is required.** Without it, RAW2 text at n = 160 goes from 563 KB to
  65.6 MB and its kernel time from 72 ms to 3.0 s †.
- **This package differs from the measured build in one way: it does not use Mathlib.** The
  measured build depended on Mathlib for one tactic (`nth_rewrite`), the `lemma` and `Type*`
  syntax, `ℕ`, and one `aesop` call, all in lemma proofs of Yolo's file. Dropping Mathlib cut the
  build from about 28,700 jobs (Mathlib's whole shared library) to about 1,600. To check this
  changes nothing measured: every timing-independent value (term tree sizes, distinct subterms,
  raw-text bytes, `raw_let` counts, axioms, errors) is identical to the original on all n ≤ 80
  goals, all 15 examples and the proof mode rows (`bench/compare_deterministic.py`), and the
  interleaved `shuf_80` reruns above agree between the two builds within 1.5% on replay and RAW
  and within 4% on RAW2, with no consistent direction. One side effect: the file route's import time
  (a plain file importing the package) is 1.3 s instead of 2.5 s (one smoke run,
  `results/rerun-2026-12-19/fileroute-smoke/`).
- Medians and ranges are over fresh processes; kernel and parse times are also repeated 3 to 5
  times inside each process.

## Results

- [`results/original/TABLES.md`](results/original/TABLES.md): every table (Yolo baseline, the floor,
  RAW, RAW2, reconstruction and end to end, term and text sizes, kernel time by declaration form,
  Iris-Lean proof mode, interpreted Yolo, Yolo's examples, file route), generated from the raw data
  in the same folder by `python3 bench/report.py results/original`.
- [`results/original/`](results/original/): the raw measurements (one JSON per run group; values
  per process), the run logs, the file-route profiler outputs, and `loaded.json`, which lists the
  † rows.
- [`results/rerun-2026-12-19/`](results/rerun-2026-12-19/): the reruns above (`ab-shuf_80-run1/`, `ab-shuf_80-run2/`, each
  with `load.log`), and a one-process pass over all n ≤ 80 goals, the examples and four proof mode
  goals in this package's build (`equivalence/`; loaded machine, use it for the identity check, not
  for timings).

The original measurements were taken on 2026-12-18 on a 16-core Neoverse-N1 (aarch64), 30 GB RAM,
Ubuntu 26.04.1, Linux 7.0.0-30, with the build this package was extracted from.

## Build and reproduce

Requirements: [elan](https://github.com/leanprover/elan), git, Python 3, `bc`, about 1.2 GB of disk
for the build plus the Lean toolchain.
The toolchain (`leanprover/lean4:v4.38.0-rc1`) is pinned in `lean-toolchain`; Iris-Lean
(commit `e436bf7391e5f9527e004eb8ead074c07836b354`, branch `v4.38-rc1`), Batteries (`8002ef06`)
and Qq (`4169ba6a`) are pinned in `lake-manifest.json`. No Mathlib.

```sh
git clone <this repository> yolo-raw-terms && cd yolo-raw-terms
lake build SPLean SPLean.Bench.RawEmit:dynlib SPLean.Bench.Harness:dynlib SPLean.Bench.Aligned:dynlib
bench/headline.sh results/my-run          # shuf_80 in 5 fresh processes, then the headline table
```

The build compiles Iris-Lean, Batteries, Qq and LeanSSR to native shared libraries (about 1,600
jobs; see the reproduction record below for timings). The 15 `declaration uses 'sorry'` warnings
are Yolo's own examples, which ship in unverified mode.

More:

```sh
bench/lean_native.sh bench/gen/shuf_80.lean     # one run; prints BENCH<TAB>decl<TAB>metric<TAB>value lines
python3 bench/run.py results/my-run/native_main.json 5 native bench/gen/rot_40.lean   # any goal, 5 processes
python3 bench/report.py results/my-run          # tables for whatever is in the folder
python3 bench/compare_deterministic.py results/original results/my-run   # same proofs as ours?
bench/run_all.sh results/my-run                 # the whole matrix, one process at a time (hours)
bench/gen_all.sh                                # regenerate every benchmark file (identical to the committed ones)
```

Measure on an otherwise idle machine, one process at a time.

### Reproduction record

From a fresh clone of this repository into an empty directory, on 2026-12-19:

Commands, run in an empty directory on the shared 16-core machine (Lean toolchain already
installed by elan; Iris-Lean, Batteries and Qq fetched from GitHub; nothing reused from another
build):

```sh
git clone <this repository> yolo-raw-terms && cd yolo-raw-terms     # at commit 7df1e60
lake build SPLean SPLean.Bench.RawEmit:dynlib SPLean.Bench.Harness:dynlib SPLean.Bench.Aligned:dynlib
bench/headline.sh results/clean-clone 5
python3 bench/compare_deterministic.py results/original results/clean-clone
```

- Build: succeeded, 1,616 jobs, **4 min 6 s** wall (19 min CPU), including the dependency
  fetches; 1.1 GB in `.lake/`. Load average 2.7 at the start.
- Headline: 5 fresh processes, 2 min 40 s, load average 4.3 to 4.8 (not quiet):

  | path | original (quiet) | clean clone (loaded) |
  |---|---:|---:|
  | Yolo replay, after-search cost | 897 ms | 911 ms |
  | RAW, after-search cost | 100 ms | 102 ms |
  | RAW2, after-search cost | 35.9 ms | 36.5 ms |
  | unverified Yolo (YO) | 12.0 ms | 11.5 ms |

- All timing-independent values for `shuf_80` (29) are identical to the original.
- Data: [`results/rerun-2026-12-19/clean-clone/`](results/rerun-2026-12-19/clean-clone/).

## Files

| path | what it is |
|---|---|
| `SPLean/Extra/NWO_general.lean` | Yolo's Iris-Lean instance (search, script, reconstruction lemmas, `xsimp'`, 15 examples). From the Yolo artifact, ported. |
| `SPLean/Common/Util.lean` | Yolo's helpers (options `hsimp.yolo`, script store `tacticScriptRef`). From the Yolo artifact, ported. |
| `SPLean/Common/MathlibShim.lean` | `Type*`, `lemma`, `ℕ` from Mathlib, so the package builds without Mathlib. |
| `SPLean.lean` | library root. |
| `SPLean/Bench/Harness.lean` | timers, `#copy_scripts`, `#raw_bench` (term sizes, print, parse, kernel in five forms). |
| `SPLean/Bench/RawEmit.lean` | RAW: `yolo_raw`, script → raw text with Yolo's lemmas. |
| `SPLean/Bench/Aligned.lean` | RAW2: `yolo_raw2`, script → raw text with kernel-aligned lemmas `al_*`. |
| `vendor/lean-ssr/` | LeanSSR, which Yolo uses; vendored, toolchain bumped. |
| `bench/gen.py`, `bench/gen_all.sh` | benchmark file generator; `gen/`, `gen_ipm/`, `gen_interp/` are its output. |
| `bench/gen/{shuf,rev,rot,same}_{10,40,80,160}.lean` | goals in modes YO, PR (replay), RAW, RAW2; `examples.lean`: Yolo's 15 examples. |
| `bench/gen_ipm/`, `bench/gen_interp/` | the same goals for Iris-Lean's proof mode, and for interpreted Yolo. |
| `bench/lean_native.sh`, `bench/lean_interp.sh` | run `lean` on one file with all tactic code native, or with Yolo interpreted. |
| `bench/run.py` | run files in fresh processes, collect `BENCH` lines into JSON. |
| `bench/run_all.sh`, `bench/headline.sh` | the full matrix; the headline goal only. |
| `bench/report.py` | every table from a results folder. |
| `bench/compare_deterministic.py` | compare timing-independent values of two results folders. |
| `bench/fileroute/` | file route: `mk.py` turns a dumped proof text (`dump/`) into `theorem q : raw⟦ … ⟧ := raw⟦ … ⟧`; `run.sh` times such files. |
| `results/` | measurements, see [Results](#results). |
| `NOTICE.md`, `LICENSES/`, `LICENSE-TODO.md` | provenance, changes and licences. |

Goal families (`n` atoms, right-nested `∗`): `shuf`: `H₁ … Hₙ`, both sides shuffled (seed
2026 + n, the convention of Yolo's own SPLean cancellation benchmark); `same`:
`P 0 ∗ … ∗ P (n-1) ⊢` the same; `rev`: right side reversed; `rot`: right side rotated by one.

Modes: **YO** Yolo unverified (`hsimp.yolo true`, closes with `sorry`); **PR** Yolo's replay
(`hsimp.yolo false`, script from the YO run in the same process); **RAW** `yolo_raw`; **RAW2**
`yolo_raw2`; **IPM** Iris-Lean's proof mode (`iintro ⟨H…⟩; iframe`), as a reference.

## Licence and credits

- Code derived from the Yolo artifact, LeanSSR and Mathlib is under the Apache License 2.0;
  [`NOTICE.md`](NOTICE.md) lists the files, their sources and every change.
- **No licence has been chosen yet for this package's own files** (`SPLean/Bench/`, `bench/`,
  `results/`, the docs): see [`LICENSE-TODO.md`](LICENSE-TODO.md).

Yolo is the work of Valentin Mikhalchuk, Vladimir Gladshtein and Ilya Sergey. If you use this,
please cite their paper:

```bibtex
@InProceedings{mikhalchuk_et_al:LIPIcs.ITP.2026.6,
  author =	{Mikhalchuk, Valentin and Gladshtein, Vladimir and Sergey, Ilya},
  title =	{{Lazy Proof Automation for Separation Logic}},
  booktitle =	{17th International Conference on Interactive Theorem Proving (ITP 2026)},
  pages =	{6:1--6:18},
  series =	{Leibniz International Proceedings in Informatics (LIPIcs)},
  year =	{2026},
  volume =	{382},
  publisher =	{Schloss Dagstuhl -- Leibniz-Zentrum f{\"u}r Informatik},
  doi =		{10.4230/LIPIcs.ITP.2026.6}
}
```

- Paper: <https://doi.org/10.4230/LIPIcs.ITP.2026.6>
  ([author PDF](https://ilyasergey.net/assets/pdf/papers/yolo-itp26.pdf))
- Repository: <https://github.com/verse-lab/yolo>
- Artifact: Zenodo record 20366499, <https://doi.org/10.5281/zenodo.20366499>

Raw terms are Lean's ([lean4 PR #16919](https://github.com/leanprover/lean4/pull/16919)).
Iris-Lean: <https://github.com/leanprover-community/iris-lean>.
