### Headline: `shuf_80`

Goal `shuf_80`; unverified Yolo (YO, `xsimp'` with `sorry`) takes 11.3 ms.

| path | after-search cost | of which kernel | end to end | against unverified Yolo |
|---|---:|---:|---:|---:|
| Yolo replay (tactic script through the elaborator) | 880 ms | 102 ms | 891 ms | 79× |
| floor: raw text of the replayed proof, parse + kernel | 112 ms | 104 ms | – | – |
| RAW: script → raw text, Yolo's lemmas | 101 ms | 93.3 ms | 110 ms | 9.8× |
| RAW2: script → raw text, kernel-aligned lemmas | 35.3 ms | 14.5 ms | 44.6 ms | 3.9× |

### Yolo baseline (ms; median (min–max) over fresh processes)

| goal | YO: `xsimp'` (search, `sorry`) | `hMain` alone | PR: replay tactic | PR: kernel | PR: replay + kernel |
|---|---:|---:|---:|---:|---:|
| shuf_80 | 11.3 (11.1–11.6) | 9.3 (9.2–9.6) | 777 (761–802) | 102 (101–104) | 879.5 |

### Floor: raw text of the replayed proof (ms)

| goal | replay tactic | `exprToRaw` (print) | text bytes | `RawTerm.parse` | kernel on parsed term | parse + kernel | share of replay + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 777 | 168 | 74,146 | 8.4 (7.9–9.5) | 104 (102–106) | 112.2 | 12.8% |

### RAW: certificate compiled to raw text, Yolo's lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 1.3 (1.3–1.5) | 79,540 | 1,920 | 5.8 (5.6–5.9) | 0.8 (0.7–0.8) | 93.3 (91.9–95.3) | 101.1 |

### RAW2: certificate compiled to raw text, aligned lemmas (ms)

| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 2.9 (2.8–3.1) | 199,682 | 3,609 | 15.3 (15.1–15.5) | 2.6 (2.5–2.7) | 14.5 (13.2–17.4) | 35.3 |

### Reconstruction cost and end-to-end time (ms, medians)

| goal | search | reconstruction: replay | RAW | RAW2 | RAW removes | RAW2 removes | end to end: replay | RAW | RAW2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| shuf_80 | 9.3 | 879.5 | 101.1 | 35.3 | 88.5% | 96.0% | 890.9 | 110.4 | 44.6 |

