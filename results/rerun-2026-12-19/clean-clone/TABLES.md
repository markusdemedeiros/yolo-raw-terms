### Headline: `shuf_80`

Goal `shuf_80`; unverified Yolo (YO, `xsimp'` with `sorry`) takes 11.5 ms.

| path | after-search cost | of which kernel | end to end | against unverified Yolo |
|---|---:|---:|---:|---:|
| Yolo replay (tactic script through the elaborator) | 911 ms | 104 ms | 923 ms | 80× |
| floor: raw text of the replayed proof, parse + kernel | 113 ms | 104 ms | – | – |
| RAW: script → raw text, Yolo's lemmas | 102 ms | 94.6 ms | 112 ms | 9.7× |
| RAW2: script → raw text, kernel-aligned lemmas | 36.5 ms | 16.0 ms | 46.0 ms | 4.0× |

### Yolo baseline (ms; median (min–max) over fresh processes)

| goal | YO: `xsimp'` (search, `sorry`) | `hMain` alone | PR: replay tactic | PR: kernel | PR: replay + kernel |
|---|---:|---:|---:|---:|---:|
| shuf_80 | 11.5 (11.3–11.8) | 9.5 (9.1–9.8) | 807 (777–814) | 104 (101–105) | 911.1 |

### Floor: raw text of the replayed proof (ms)

| goal | replay tactic | `exprToRaw` (print) | text bytes | `RawTerm.parse` | kernel on parsed term | parse + kernel | share of replay + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 807 | 171 | 74,146 | 9.0 (7.7–9.6) | 104 (103–106) | 113.0 | 12.4% |

### RAW: certificate compiled to raw text, Yolo's lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 1.2 (1.2–1.4) | 79,540 | 1,920 | 5.6 (5.6–5.9) | 0.7 (0.6–0.9) | 94.6 (93.3–95.7) | 102.2 |

### RAW2: certificate compiled to raw text, aligned lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 2.8 (2.7–2.8) | 199,682 | 3,609 | 15.1 (15.0–15.7) | 2.5 (2.5–2.7) | 16.0 (14.7–17.5) | 36.5 |

### Reconstruction cost and end-to-end time (ms, medians)

| goal | search | reconstruction: replay | RAW | RAW2 | RAW removes | RAW2 removes | end to end: replay | RAW | RAW2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 9.5 | 911.1 | 102.2 | 36.5 | 88.8% | 96.0% | 922.6 | 111.7 | 46.0 |

