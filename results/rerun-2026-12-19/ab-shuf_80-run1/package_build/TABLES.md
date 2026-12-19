### Headline: `shuf_80`

Goal `shuf_80`; unverified Yolo (YO, `xsimp'` with `sorry`) takes 11.5 ms.

| path | after-search cost | of which kernel | end to end | against unverified Yolo |
|---|---:|---:|---:|---:|
| Yolo replay (tactic script through the elaborator) | 886 ms | 101 ms | 897 ms | 78× |
| floor: raw text of the replayed proof, parse + kernel | 110 ms | 102 ms | – | – |
| RAW: script → raw text, Yolo's lemmas | 101 ms | 93.4 ms | 110 ms | 9.6× |
| RAW2: script → raw text, kernel-aligned lemmas | 36.0 ms | 15.9 ms | 45.4 ms | 3.9× |

### Yolo baseline (ms; median (min–max) over fresh processes)

| goal | YO: `xsimp'` (search, `sorry`) | `hMain` alone | PR: replay tactic | PR: kernel | PR: replay + kernel |
|---|---:|---:|---:|---:|---:|
| shuf_80 | 11.5 (11.3–11.7) | 9.3 (9.1–10.0) | 785 (770–811) | 101 (100–103) | 885.6 |

### Floor: raw text of the replayed proof (ms)

| goal | replay tactic | `exprToRaw` (print) | text bytes | `RawTerm.parse` | kernel on parsed term | parse + kernel | share of replay + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 785 | 169 | 74,146 | 7.6 (7.2–8.4) | 102 (100–103) | 109.7 | 12.4% |

### RAW: certificate compiled to raw text, Yolo's lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 1.2 (1.2–1.3) | 79,540 | 1,920 | 5.6 (5.5–5.7) | 0.7 (0.7–0.8) | 93.4 (92.7–93.8) | 101.0 |

### RAW2: certificate compiled to raw text, aligned lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 2.8 (2.7–2.9) | 199,682 | 3,609 | 14.9 (14.7–15.1) | 2.5 (2.3–2.8) | 15.9 (14.1–16.3) | 36.0 |

### Reconstruction cost and end-to-end time (ms, medians)

| goal | search | reconstruction: replay | RAW | RAW2 | RAW removes | RAW2 removes | end to end: replay | RAW | RAW2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 9.3 | 885.6 | 101.0 | 36.0 | 88.6% | 95.9% | 897.1 | 110.3 | 45.4 |

