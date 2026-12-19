#!/usr/bin/env python3
"""Check that two result directories hold the same proofs.

Usage: compare_deterministic.py <results-dir-A> <results-dir-B>

Compares the values that do not depend on timing (term tree size, distinct subterms, raw-text
bytes and `raw_let` counts, `sorry` flags) for every goal present in both, plus the error and
axiom messages.  Identical values mean both builds produced proof terms of the same shape.
"""
import json,sys
A=sys.argv[1]; B=sys.argv[2]
det=("term.","raw.text_bytes","raw.text_raw_lets","raw.share.bytes","raw.share.raw_lets","raw.noshare.bytes")
import os
for name in ["native_main.json","native_examples.json","native_ipm.json"]:
    if not (os.path.exists(f"{A}/{name}") and os.path.exists(f"{B}/{name}")): continue
    a=json.load(open(f"{A}/{name}")); b=json.load(open(f"{B}/{name}"))
    same=diff=0; missing=[]
    for stem in b:
        if stem not in a: missing.append(stem); continue
        va=a[stem]["values"]; vb=b[stem]["values"]
        ka={k for k in va if any(d in k.split("|")[1] for d in det)}
        kb={k for k in vb if any(d in k.split("|")[1] for d in det)}
        if ka!=kb: print(name,stem,"key sets differ",sorted(ka^kb)[:5])
        for k in ka&kb:
            if va[k][0]==vb[k][0]: same+=1
            else: diff+=1; print(name,stem,k,va[k][0],vb[k][0])
        na=sorted(set(a[stem]["notes"])); nb=sorted(set(b[stem]["notes"]))
        if na!=nb: print(name,stem,"notes differ:\n  A",na[:6],"\n  B",nb[:6])
    print(name,"identical deterministic values:",same,"different:",diff,"stems:",len(b),"missing",missing)
