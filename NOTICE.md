# Notices, provenance and changes

This package contains code from three outside sources. Each is under the Apache License 2.0,
whose text is in [`LICENSES/Apache-2.0.txt`](LICENSES/Apache-2.0.txt).

## 1. Yolo (Iris-Lean case study)

- **Source:** the artifact for the paper *Lazy Proof Automation for Separation Logic* by Valentin
  Mikhalchuk, Vladimir Gladshtein and Ilya Sergey (ITP 2026), Zenodo record
  [20366499](https://zenodo.org/records/20366499) (DOI
  [10.5281/zenodo.20366499](https://doi.org/10.5281/zenodo.20366499)), file
  `YOLO_artefact.zip`, folder `YOLO/case-studies/iris-lean/`.
- **Licence:** Apache License 2.0, as stated in the Zenodo record's metadata. The zip itself holds
  no licence file and the source files carry no headers.
- **Files derived from it:**

  | file here | file in the artifact |
  |---|---|
  | `SPLean/Extra/NWO_general.lean` | `SPLean/Extra/NWO_general.lean` |
  | `SPLean/Common/Util.lean` | `SPLean/Common/Util.lean` |
  | `SPLean.lean` | `SPLean.lean` |

- **Changes** (each derived file starts with a notice; `git log -p -- <file>` shows every change,
  and the first commit holds the files unmodified):
  - Port to Lean v4.38.0-rc1 and Iris-Lean v4.38-rc1: tactic renames `ipure_intro` →
    `ipureintro` and `iemp_intro` → `iempintro`; lemma rename `Iris.BI.wand_mono_l` →
    `Iris.BI.wand_mono_left`; `open Iris.BI hiding sep Embed` (the new `Iris.BI.Embed` clashes);
    `Options.empty` for `KVMap.empty`.
  - `sep_norm`: `rw [←sep_norm_eq]` → `rewrite [←sep_norm_eq]`. In this Iris-Lean version
    `Entails.rfl` is tagged `@[refl]`, so `rw`'s closing `rfl` solves goals of the form `H ⊢ H`
    and the next replay step then failed. This change matters for results (see the README).
  - Mathlib removed: the imports of `Mathlib.Data.Set.Function` and `Mathlib.Tactic.NthRewrite`
    are gone; `nth_rewrite 1 [e]` → `rewrite (occs := .pos [1]) [e]` in four lemma proofs; one
    `by aesop` → `by simp [ll', ← Heq]` in the proof of `process_cancel_right_`; the unused
    `Function.invFunOn_app_eq` (it needs Mathlib's `Set`) is removed. These touch lemma proofs
    only, not lemma statements and not the tactics Yolo runs.
  - `SPLean.lean`: comment lines dropped.
  - Only these three files are taken; the artifact's other SPLean files are not used.

## 2. LeanSSR (`vendor/lean-ssr/`)

- **Source:** LeanSSR as vendored in the Yolo repository,
  [verse-lab/yolo](https://github.com/verse-lab/yolo), branch `jar-extension`, commit
  `a7a5186009b42d37648e4924464471fd930b211d`, folder `vendor/lean-ssr/` (upstream:
  [verse-lab/lean-ssr](https://github.com/verse-lab/lean-ssr)).
- **Licence:** Apache License 2.0, file `vendor/lean-ssr/LICENSE` (Copyright 2024 Vladimir
  Gladshtein, George Pîrlea, Ilya Sergey), kept as is.
- **Changes:** only the `Ssreflect` library, `README.md`, `LICENSE`, `lakefile.lean`,
  `lean-toolchain` and `.gitignore` are kept (the `Examples`, `Talk`, `Tests` folders are left
  out); toolchain v4.36.0 → v4.38.0-rc1; Batteries `v4.36.0` → `v4.38.0-rc1`; library glob
  `.submodules` → `.andSubmodules`. `lakefile.lean` carries a notice.

## 3. Mathlib (`SPLean/Common/MathlibShim.lean`)

- **Source:** [Mathlib](https://github.com/leanprover-community/mathlib4), files
  `Mathlib/Tactic/TypeStar.lean` (Copyright (c) 2023 Kyle Miller; authors Kyle Miller, Thomas R.
  Murrills) and `Mathlib/Tactic/Lemma.lean` (Copyright (c) 2021 Mario Carneiro; authors Mario
  Carneiro, Kyle Miller), and the `ℕ` notation.
- **Licence:** Apache License 2.0.
- **Changes:** module-system keywords and doc options removed, names put in a `YoloShim`
  namespace. The file header says this.

## Dependencies fetched at build time (not redistributed here)

Iris-Lean (Apache License 2.0), Batteries and Qq, at the exact commits in `lake-manifest.json`.

## Our own additions

Everything else (`SPLean/Bench/`, `bench/`, `results/`, `README.md`, this file) was written for
this experiment. **No licence has been chosen for these files yet: see
[`LICENSE-TODO.md`](LICENSE-TODO.md).**

Two ideas come from the Yolo repository's `jar-extension` branch, which has no licence file;
no code from it is included:

- the benchmark layout of `bench/gen.py` (one copy of each theorem per mode in namespaces
  `B_YO`, `B_PR`, and handing recorded scripts from `B_YO` to `B_PR`), and the seed convention of
  the shuffled goals (`random.Random(2026 + n)`, left side shuffled first), kept so the `shuf`
  goals match Yolo's own SPLean cancellation benchmark;
- the observation, from its `SPLean/Experiments/KernelCost.lean`, that proof steps whose
  premises match syntactically are much cheaper for the kernel. `SPLean/Bench/Aligned.lean`
  applies that idea to Iris-Lean with its own lemmas and its own raw-text emitter.
