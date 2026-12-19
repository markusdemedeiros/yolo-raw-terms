#!/usr/bin/env python3
"""Render a results directory as markdown tables.

Usage: report.py <results-dir> [table ...]

Tables: headline yolo floor raw raw2 summary sizes kernel ipm interp examples fileroute
(default: all, in that order).

Input files in <results-dir> (any may be missing; its tables are then empty):
  native_main.json, native_160_{shuf,rev,rot,same}.json   main matrix (bench/run.py output)
  native_ipm.json, interp_main.json, native_examples.json
  fileroute/<file>.<rep>.out + fileroute.log               file route (bench/fileroute/run.sh)
  loaded.json   optional: {"rows": [...], "tables": [...], "note": "..."}; listed goal rows and
                whole tables are marked with a dagger (measured on a loaded machine).
"""
import json, re, statistics, sys
from pathlib import Path

D = Path(sys.argv[1])
WANT = sys.argv[2:]
LOADED = json.loads((D / "loaded.json").read_text()) if (D / "loaded.json").exists() else {"rows": [], "tables": []}

def tag(stem):
    """Row label, with a dagger if that row was measured on a loaded machine."""
    return f"{stem} †" if stem in LOADED.get("rows", []) else stem

def load(name):
    p = D / name
    return json.loads(p.read_text()) if p.exists() else {}

def stat(entry, key):
    v = entry.get("values", {}).get(key)
    if not v or not all(isinstance(x, (int, float)) for x in v): return None
    return statistics.median(v), min(v), max(v), len(v)

def ms(entry, key, spread=True):
    s = stat(entry, key)
    if s is None: return "–"
    med, lo, hi, n = s
    f = lambda x: f"{x/1000:.1f}" if x < 100000 else f"{x/1000:.0f}"
    return f"{f(med)} ({f(lo)}–{f(hi)})" if spread else f(med)

def num(entry, key):
    s = stat(entry, key)
    if s is None: return "–"
    x = s[0]
    return f"{x:,.0f}"

def med(entry, key):
    s = stat(entry, key)
    return None if s is None else s[0]

def order(res):
    def k(stem):
        fam, _, n = stem.partition("_")
        return (["shuf", "rev", "rot", "same"].index(fam) if fam in ("shuf", "rev", "rot", "same") else 9, int(n) if n.isdigit() else 0)
    return sorted(res, key=k)

main = load("native_main.json")
for fam in ("shuf", "rev", "rot", "same"):
    main.update(load(f"native_160_{fam}.json"))
ipm = load("native_ipm.json"); interp = load("interp_main.json")
ex = load("native_examples.json")

def recon(e, m):
    ks = [f"B_{m}.q|raw.emit_us", f"B_{m}.q|raw.parse_us", f"B_{m}.q|raw.instantiate_us", f"B_{m}.q|orig.kernel_thm_us"]
    vs = [med(e, k) for k in ks]
    return None if None in vs else sum(vs)

def yolo_table(res):
    out = ["| goal | YO: `xsimp'` (search, `sorry`) | `hMain` alone | PR: replay tactic | PR: kernel | PR: replay + kernel |",
           "|---|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]
        pr = med(e, "B_PR.q|tactic_us"); prk = med(e, "B_PR.q|orig.kernel_thm_us")
        tot = "–" if None in (pr, prk) else f"{(pr+prk)/1000:.1f}"
        out.append("| " + " | ".join([tag(stem), ms(e, "B_YO.q|tactic_us"), ms(e, "B_RAW.q|raw.search_us"),
            ms(e, "B_PR.q|tactic_us"), ms(e, "B_PR.q|orig.kernel_thm_us"), tot]) + " |")
    return "\n".join(out)

def raw_table(res, m):
    out = ["| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |",
           "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]; d = f"B_{m}.q"
        r = recon(e, m)
        out.append("| " + " | ".join([tag(stem), ms(e, f"{d}|raw.emit_us"), num(e, f"{d}|raw.text_bytes"), num(e, f"{d}|raw.text_raw_lets"),
            ms(e, f"{d}|raw.parse_us"), ms(e, f"{d}|raw.instantiate_us"), ms(e, f"{d}|orig.kernel_thm_us"),
            "–" if r is None else f"{r/1000:.1f}"]) + " |")
    return "\n".join(out)

def summary_table(res):
    out = ["| goal | search | reconstruction: replay | RAW | RAW2 | RAW removes | RAW2 removes | end to end: replay | RAW | RAW2 |",
           "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]
        yo = med(e, "B_YO.q|tactic_us"); hm = med(e, "B_RAW.q|raw.search_us")
        pr = med(e, "B_PR.q|tactic_us"); prk = med(e, "B_PR.q|orig.kernel_thm_us")
        r1 = recon(e, "RAW"); r2 = recon(e, "RAW2")
        if None in (yo, pr, prk, hm): continue
        rec = pr + prk
        f = lambda x: "–" if x is None else f"{x/1000:.1f}"
        pct = lambda x: "–" if x is None else f"{100*(1-x/rec):.1f}%"
        out.append(f"| {tag(stem)} | {f(hm)} | {f(rec)} | {f(r1)} | {f(r2)} | {pct(r1)} | {pct(r2)} | {f(yo+rec)} | {f(None if r1 is None else hm+r1)} | {f(None if r2 is None else hm+r2)} |")
    return "\n".join(out)

def floor_table(res):
    out = ["| goal | replay tactic | `exprToRaw` (print) | text bytes | `RawTerm.parse` | kernel on parsed term | parse + kernel | share of replay + kernel |",
           "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]; d = "B_PR.q"
        pr = med(e, f"{d}|tactic_us"); prk = med(e, f"{d}|orig.kernel_thm_us")
        pa = med(e, f"{d}|raw.share.parse_us"); k = med(e, f"{d}|raw.share.kernel_thm_us")
        if None in (pr, prk, pa, k): continue
        out.append("| " + " | ".join([tag(stem), ms(e, f"{d}|tactic_us", False), ms(e, f"{d}|raw.share.print_us", False), num(e, f"{d}|raw.share.bytes"),
            ms(e, f"{d}|raw.share.parse_us"), ms(e, f"{d}|raw.share.kernel_thm_us"), f"{(pa+k)/1000:.1f}", f"{100*(pa+k)/(pr+prk):.1f}%"]) + " |")
    return "\n".join(out)

def size_table(res):
    out = ["| goal | term | tree size | distinct subterms | raw bytes (shared) | `raw_let`s | raw bytes (no sharing) | print | parse shared | parse unshared | kernel after shared parse | kernel after unshared parse |",
           "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]
        for m, label in (("PR", "replay"), ("RAW", "raw"), ("RAW2", "raw2")):
            d = f"B_{m}.q"
            if med(e, f"{d}|term.tree_size") is None: continue
            out.append("| " + " | ".join([tag(stem), label, num(e, f"{d}|term.tree_size"), num(e, f"{d}|term.dag_size"),
                num(e, f"{d}|raw.share.bytes"), num(e, f"{d}|raw.share.raw_lets"), num(e, f"{d}|raw.noshare.bytes"),
                ms(e, f"{d}|raw.share.print_us", False), ms(e, f"{d}|raw.share.parse_us", False),
                ms(e, f"{d}|raw.noshare.parse_us", False), ms(e, f"{d}|raw.share.kernel_thm_us", False),
                ms(e, f"{d}|raw.noshare.kernel_thm_us", False)]) + " |")
    return "\n".join(out)

def kernel_table(res):
    out = ["| goal | term | theorem, inline statement | definition | opaque | theorem, statement behind `def` | the `def` itself | `addDecl` (theorem) |",
           "|---|---|---:|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]
        for m, label in (("PR", "replay"), ("RAW", "raw"), ("RAW2", "raw2")):
            d = f"B_{m}.q"
            if med(e, f"{d}|orig.kernel_thm_us") is None: continue
            out.append("| " + " | ".join([tag(stem), label] + [ms(e, f"{d}|orig.{k}") for k in
                ("kernel_thm_us", "kernel_defn_us", "kernel_opaque_us", "kernel_thm_behind_def_us", "kernel_stmt_def_us", "addDecl_thm_us")]) + " |")
    return "\n".join(out)

def ipm_table(res):
    out = ["| goal | `iintro` + `iframe` tactic | kernel (theorem) | kernel (definition) | tree size | distinct subterms |", "|---|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]; d = "B_IPM.q"
        out.append("| " + " | ".join([tag(stem), ms(e, f"{d}|tactic_us"), ms(e, f"{d}|orig.kernel_thm_us"), ms(e, f"{d}|orig.kernel_defn_us"),
                                      num(e, f"{d}|term.tree_size"), num(e, f"{d}|term.dag_size")]) + " |")
    return "\n".join(out)

def interp_table(res, nat):
    out = ["| goal | search, interpreted | search, native | replay tactic, interpreted | replay tactic, native |", "|---|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]; n = nat.get(stem, {})
        out.append("| " + " | ".join([tag(stem), ms(e, "B_YO.q|tactic_us"), ms(n, "B_YO.q|tactic_us"), ms(e, "B_PR.q|tactic_us"), ms(n, "B_PR.q|tactic_us")]) + " |")
    return "\n".join(out)

def examples_table(res):
    e = res.get("examples")
    if not e: return ""
    names = sorted({k.split("|")[0].split(".", 1)[1] for k in e["values"] if k.startswith("B_YO.")},
                   key=lambda n: list(e["values"]).index(f"B_YO.{n}|tactic_us"))
    out = ["| example | search | replay tactic | replay kernel | raw: emit+parse+inst. | raw: kernel | replay total | raw total | raw removes |", "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for n in names:
        yo = med(e, f"B_YO.{n}|tactic_us"); pr = med(e, f"B_PR.{n}|tactic_us"); prk = med(e, f"B_PR.{n}|orig.kernel_thm_us")
        sorry = e["values"].get(f"B_RAW.{n}|term.has_sorry", ["true"])[0] == "true"
        parts = [med(e, f"B_RAW.{n}|raw.{k}_us") for k in ("emit", "parse", "instantiate")]
        rk = med(e, f"B_RAW.{n}|orig.kernel_thm_us")
        f = lambda x: "–" if x is None else f"{x/1000:.2f}"
        if pr is None or prk is None:
            out.append(f"| {n} | {f(yo)} | failed | – | – | – | – | – | – |")
        elif sorry or None in parts:
            out.append(f"| {n} | {f(yo)} | {f(pr)} | {f(prk)} | unsupported (wand) | – | {f(pr+prk)} | – | – |")
        else:
            raw = sum(parts)
            out.append(f"| {n} | {f(yo)} | {f(pr)} | {f(prk)} | {f(raw)} | {f(rk)} | {f(pr+prk)} | {f(raw+rk)} | {100*(1-(raw+rk)/(pr+prk)):.0f}% |")
    return "\n".join(out)

def headline_table(res, stem="shuf_80"):
    """The summary table: cost after the search, its kernel part, end to end, and the factor
    against Yolo's unverified run (YO), for one goal."""
    e = res.get(stem)
    if not e: return f"(no data for {stem})"
    yo = med(e, "B_YO.q|tactic_us"); hm = med(e, "B_RAW.q|raw.search_us")
    pr = med(e, "B_PR.q|tactic_us"); prk = med(e, "B_PR.q|orig.kernel_thm_us")
    fp = med(e, "B_PR.q|raw.share.parse_us"); fk = med(e, "B_PR.q|raw.share.kernel_thm_us")
    r1 = recon(e, "RAW"); r2 = recon(e, "RAW2")
    k1 = med(e, "B_RAW.q|orig.kernel_thm_us"); k2 = med(e, "B_RAW2.q|orig.kernel_thm_us")
    f = lambda x: "–" if x is None else (f"{x/1000:.1f} ms" if x < 100000 else f"{x/1000:.0f} ms")
    x = lambda t: "–" if None in (t, yo) else f"{t/yo:.1f}×" if t / yo < 10 else f"{t/yo:.0f}×"
    e2e = lambda a, b: None if None in (a, b) else a + b
    rows = [
        ("Yolo replay (tactic script through the elaborator)", None if None in (pr, prk) else pr + prk, prk, e2e(yo, None if None in (pr, prk) else pr + prk)),
        ("floor: raw text of the replayed proof, parse + kernel", None if None in (fp, fk) else fp + fk, fk, None),
        ("RAW: script → raw text, Yolo's lemmas", r1, k1, e2e(hm, r1)),
        ("RAW2: script → raw text, kernel-aligned lemmas", r2, k2, e2e(hm, r2)),
    ]
    out = [f"Goal `{tag(stem)}`; unverified Yolo (YO, `xsimp'` with `sorry`) takes {f(yo)}.", "",
           "| path | after-search cost | of which kernel | end to end | against unverified Yolo |",
           "|---|---:|---:|---:|---:|"]
    for label, a, k, t in rows:
        out.append(f"| {label} | {f(a)} | {f(k)} | {f(t)} | {x(t)} |")
    return "\n".join(out)

def fileroute_table():
    """File route: `theorem q : raw⟦ stmt ⟧ := raw⟦ proof ⟧` files timed with the profiler."""
    fr = D / "fileroute"; log = D / "fileroute.log"
    if not fr.is_dir() or not log.exists(): return ""
    walls = {}
    for line in log.read_text().splitlines():
        m = re.match(r"(\S+) rep=(\d+) rc=(\d+) wall_s=([\d.]+)", line)
        if m: walls.setdefault(m.group(1), []).append(float(m.group(4)))
    dump = Path(__file__).resolve().parent / "fileroute" / "dump"
    def first(text, label):
        # The theorem `q` is by far the largest command in each file (the others are `set_option`,
        # `#print axioms` and, in the def files, the small `def S`), so take the largest entry.
        vs = [float(a) * (1000 if u == "s" else 1) for a, u in re.findall(rf"^{label} took ([\d.]+)(ms|s)$", text, re.M)]
        return max(vs) if vs else None
    def mstat(vals):
        vals = [v for v in vals if v is not None]
        if not vals: return "–"
        g = lambda v: f"{v:.1f}" if v < 100 else f"{v:.0f}"
        return f"{g(statistics.median(vals))} ({g(min(vals))}–{g(max(vals))})"
    files = [("raw_80", "RAW, `shuf_80`", "shuf_80/B_RAW.q.raw", "imports_raw"),
             ("raw2_80", "RAW2, `shuf_80`", "shuf_80/B_RAW2.q.raw2", "imports_raw2"),
             ("raw2_def_80", "RAW2, `shuf_80`, statement behind `def S`", "shuf_80/B_RAW2.q.raw2", "imports_raw2"),
             ("raw_160", "RAW, `shuf_160`", "shuf_160/B_RAW.q.raw", "imports_raw"),
             ("raw2_160", "RAW2, `shuf_160`", "shuf_160/B_RAW2.q.raw2", "imports_raw2"),
             ("raw2_def_160", "RAW2, `shuf_160`, statement behind `def S`", "shuf_160/B_RAW2.q.raw2", "imports_raw2")]
    out = ["| file | proof text bytes | Lean parser (ms) | elaboration (ms) | share common (ms) | type checking (ms) | whole `lean` run (s) | imports only (s) | axioms |",
           "|---|---:|---:|---:|---:|---:|---:|---:|---|"]
    for stem, label, d, imp in files:
        outs = sorted(fr.glob(f"{stem}.*.out"))
        if not outs: continue
        texts = [o.read_text() for o in outs]
        ax = re.search(r"depends on axioms: \[(.*)\]", texts[0])
        size = (dump / d).stat().st_size if (dump / d).exists() else None
        ws = lambda k: "–" if not walls.get(k) else f"{statistics.median(walls[k]):.1f}"
        out.append("| " + " | ".join([label, "–" if size is None else f"{size:,}",
            mstat([first(t, "parsing") for t in texts]), mstat([first(t, "elaboration") for t in texts]),
            mstat([first(t, "share common exprs") for t in texts]), mstat([first(t, "type checking") for t in texts]),
            ws(stem), ws(imp), ax.group(1) if ax else "none found"]) + " |")
    return "\n".join(out)

def dag(name):
    return " — † all rows" if name in LOADED.get("tables", []) else ""

TABLES = [
    ("headline", "Headline: `shuf_80`", lambda: headline_table(main)),
    ("yolo", "Yolo baseline (ms; median (min–max) over fresh processes)", lambda: yolo_table(main)),
    ("floor", "Floor: raw text of the replayed proof (ms)", lambda: floor_table(main)),
    ("raw", "RAW: certificate compiled to raw text, Yolo's lemmas (ms)", lambda: raw_table(main, "RAW")),
    ("raw2", "RAW2: certificate compiled to raw text, aligned lemmas (ms)", lambda: raw_table(main, "RAW2")),
    ("summary", "Reconstruction cost and end-to-end time (ms, medians)", lambda: summary_table(main)),
    ("sizes", "Term and raw-text sizes", lambda: size_table(main)),
    ("kernel", "Kernel time by declaration form (ms)", lambda: kernel_table(main)),
    ("ipm", "Iris-Lean proof mode baseline (ms)", lambda: ipm_table(ipm)),
    ("interp", "Interpreted Yolo (as shipped) vs native (ms)", lambda: interp_table(interp, main)),
    ("examples", "Yolo's own Iris-Lean examples (ms, medians)", lambda: examples_table(ex)),
    ("fileroute", "File route: plain `theorem q : raw⟦ … ⟧ := raw⟦ … ⟧` files (median (min–max))", fileroute_table),
]

if LOADED.get("note"):
    print(f"† {LOADED['note']}\n")
for name, title, fn in TABLES:
    if WANT and name not in WANT: continue
    body = fn()
    if not body: continue
    print(f"### {title}{dag(name)}\n")
    print(body)
    print()
