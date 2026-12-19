### Headline: `shuf_80`

Goal `shuf_80`; unverified Yolo (YO, `xsimp'` with `sorry`) takes 11.4 ms.

| path | after-search cost | of which kernel | end to end | against unverified Yolo |
|---|---:|---:|---:|---:|
| Yolo replay (tactic script through the elaborator) | 886 ms | 102 ms | 897 ms | 79× |
| floor: raw text of the replayed proof, parse + kernel | 109 ms | 102 ms | – | – |
| RAW: script → raw text, Yolo's lemmas | 100 ms | 92.5 ms | 109 ms | 9.6× |
| RAW2: script → raw text, kernel-aligned lemmas | 34.5 ms | 14.2 ms | 43.8 ms | 3.8× |

### Yolo baseline (ms; median (min–max) over fresh processes)

| goal | YO: `xsimp'` (search, `sorry`) | `hMain` alone | PR: replay tactic | PR: kernel | PR: replay + kernel |
|---|---:|---:|---:|---:|---:|
| shuf_80 | 11.4 (11.2–11.8) | 9.3 (9.1–9.6) | 784 (743–807) | 102 (100–103) | 886.0 |

### Floor: raw text of the replayed proof (ms)

| goal | replay tactic | `exprToRaw` (print) | text bytes | `RawTerm.parse` | kernel on parsed term | parse + kernel | share of replay + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 784 | 169 | 74,146 | 7.5 (7.3–9.0) | 102 (102–103) | 109.1 | 12.3% |

### RAW: certificate compiled to raw text, Yolo's lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 1.3 (1.2–1.4) | 79,540 | 1,920 | 5.6 (5.6–5.7) | 0.7 (0.7–0.8) | 92.5 (92.1–94.3) | 100.1 |

### RAW2: certificate compiled to raw text, aligned lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 2.8 (2.7–2.9) | 199,682 | 3,609 | 15.0 (14.8–15.4) | 2.5 (2.3–2.6) | 14.2 (13.7–16.0) | 34.5 |

### Reconstruction cost and end-to-end time (ms, medians)

| goal | search | reconstruction: replay | RAW | RAW2 | RAW removes | RAW2 removes | end to end: replay | RAW | RAW2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 9.3 | 886.0 | 100.1 | 34.5 | 88.7% | 96.1% | 897.4 | 109.4 | 43.8 |

