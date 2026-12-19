### Headline: `shuf_80`

Goal `shuf_80`; unverified Yolo (YO, `xsimp'` with `sorry`) takes 11.4 ms.

| path | after-search cost | of which kernel | end to end | against unverified Yolo |
|---|---:|---:|---:|---:|
| Yolo replay (tactic script through the elaborator) | 874 ms | 102 ms | 886 ms | 78× |
| floor: raw text of the replayed proof, parse + kernel | 111 ms | 103 ms | – | – |
| RAW: script → raw text, Yolo's lemmas | 101 ms | 93.1 ms | 110 ms | 9.7× |
| RAW2: script → raw text, kernel-aligned lemmas | 35.9 ms | 15.6 ms | 45.2 ms | 4.0× |

### Yolo baseline (ms; median (min–max) over fresh processes)

| goal | YO: `xsimp'` (search, `sorry`) | `hMain` alone | PR: replay tactic | PR: kernel | PR: replay + kernel |
|---|---:|---:|---:|---:|---:|
| shuf_80 | 11.4 (11.0–11.6) | 9.3 (9.1–9.5) | 773 (756–779) | 102 (99.8–103) | 874.3 |

### Floor: raw text of the replayed proof (ms)

| goal | replay tactic | `exprToRaw` (print) | text bytes | `RawTerm.parse` | kernel on parsed term | parse + kernel | share of replay + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 773 | 168 | 74,146 | 7.4 (7.0–9.8) | 103 (102–104) | 110.8 | 12.7% |

### RAW: certificate compiled to raw text, Yolo's lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 1.3 (1.2–1.3) | 79,540 | 1,920 | 5.8 (5.5–5.9) | 0.7 (0.7–0.8) | 93.1 (91.4–94.1) | 100.8 |

### RAW2: certificate compiled to raw text, aligned lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 2.9 (2.8–3.1) | 199,682 | 3,609 | 15.0 (14.7–15.4) | 2.5 (2.1–2.5) | 15.6 (14.3–15.8) | 35.9 |

### Reconstruction cost and end-to-end time (ms, medians)

| goal | search | reconstruction: replay | RAW | RAW2 | RAW removes | RAW2 removes | end to end: replay | RAW | RAW2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 9.3 | 874.3 | 100.8 | 35.9 | 88.5% | 95.9% | 885.6 | 110.1 | 45.2 |

