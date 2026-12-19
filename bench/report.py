#!/usr/bin/env python3
"""Render results/*.json as markdown tables.  Usage: report.py <results-dir>"""
import json, statistics, sys
from pathlib import Path

D = Path(sys.argv[1])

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
        out.append("| " + " | ".join([stem, ms(e, "B_YO.q|tactic_us"), ms(e, "B_RAW.q|raw.search_us"),
            ms(e, "B_PR.q|tactic_us"), ms(e, "B_PR.q|orig.kernel_thm_us"), tot]) + " |")
    return "\n".join(out)

def raw_table(res, m):
    out = ["| goal | emit text | text bytes | `raw_let`s | parse | instantiate | kernel | emit + parse + inst. + kernel |",
           "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]; d = f"B_{m}.q"
        r = recon(e, m)
        out.append("| " + " | ".join([stem, ms(e, f"{d}|raw.emit_us"), num(e, f"{d}|raw.text_bytes"), num(e, f"{d}|raw.text_raw_lets"),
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
        out.append(f"| {stem} | {f(hm)} | {f(rec)} | {f(r1)} | {f(r2)} | {pct(r1)} | {pct(r2)} | {f(yo+rec)} | {f(None if r1 is None else hm+r1)} | {f(None if r2 is None else hm+r2)} |")
    return "\n".join(out)

def floor_table(res):
    out = ["| goal | replay tactic | `exprToRaw` (print) | text bytes | `RawTerm.parse` | kernel on parsed term | parse + kernel | share of replay + kernel |",
           "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]; d = "B_PR.q"
        pr = med(e, f"{d}|tactic_us"); prk = med(e, f"{d}|orig.kernel_thm_us")
        pa = med(e, f"{d}|raw.share.parse_us"); k = med(e, f"{d}|raw.share.kernel_thm_us")
        if None in (pr, prk, pa, k): continue
        out.append("| " + " | ".join([stem, ms(e, f"{d}|tactic_us", False), ms(e, f"{d}|raw.share.print_us", False), num(e, f"{d}|raw.share.bytes"),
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
            out.append("| " + " | ".join([stem, label, num(e, f"{d}|term.tree_size"), num(e, f"{d}|term.dag_size"),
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
            out.append("| " + " | ".join([stem, label] + [ms(e, f"{d}|orig.{k}") for k in
                ("kernel_thm_us", "kernel_defn_us", "kernel_opaque_us", "kernel_thm_behind_def_us", "kernel_stmt_def_us", "addDecl_thm_us")]) + " |")
    return "\n".join(out)

def ipm_table(res):
    out = ["| goal | `iintro` + `iframe` tactic | kernel (theorem) | kernel (definition) | tree size | distinct subterms |", "|---|---:|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]; d = "B_IPM.q"
        out.append("| " + " | ".join([stem, ms(e, f"{d}|tactic_us"), ms(e, f"{d}|orig.kernel_thm_us"), ms(e, f"{d}|orig.kernel_defn_us"),
                                      num(e, f"{d}|term.tree_size"), num(e, f"{d}|term.dag_size")]) + " |")
    return "\n".join(out)

def interp_table(res, nat):
    out = ["| goal | search, interpreted | search, native | replay tactic, interpreted | replay tactic, native |", "|---|---:|---:|---:|---:|"]
    for stem in order(res):
        e = res[stem]; n = nat.get(stem, {})
        out.append("| " + " | ".join([stem, ms(e, "B_YO.q|tactic_us"), ms(n, "B_YO.q|tactic_us"), ms(e, "B_PR.q|tactic_us"), ms(n, "B_PR.q|tactic_us")]) + " |")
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

print("### Yolo baseline (ms; median (min–max) over fresh processes)\n")
print(yolo_table(main))
print("\n### Floor: raw text of the replayed proof (ms)\n")
print(floor_table(main))
print("\n### RAW: certificate compiled to raw text, Yolo's lemmas (ms)\n")
print(raw_table(main, "RAW"))
print("\n### RAW2: certificate compiled to raw text, aligned lemmas (ms)\n")
print(raw_table(main, "RAW2"))
print("\n### Reconstruction cost and end-to-end time (ms, medians)\n")
print(summary_table(main))
print("\n### Term and raw-text sizes\n")
print(size_table(main))
print("\n### Kernel time by declaration form (ms)\n")
print(kernel_table(main))
print("\n### Iris-Lean proof mode baseline (ms)\n")
print(ipm_table(ipm))
print("\n### Interpreted Yolo (as shipped) vs native (ms)\n")
print(interp_table(interp, main))
print("\n### Yolo's own Iris-Lean examples (ms, medians)\n")
print(examples_table(ex))
