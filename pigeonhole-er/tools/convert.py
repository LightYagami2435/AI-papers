"""Translate a project JSON(.gz) trace to zero-based DAG indices and sequential gates.
The Lean checker reconstructs all input and gate clauses independently.
"""
import argparse
import gzip
import json
from pathlib import Path

def convert(doc):
    n, events = doc["n"], doc["events"]
    bound = n*n + (n+1)*n + (n+1)*(n-1)
    if doc.get("mode") == "grouped":
        bound += 3*n*max(n-2,0)
    elif doc.get("mode") == "alternating":
        raise ValueError("the Lean 3–3 checker uses the grouped ring order")
    inputs = [frozenset(e[1]) for e in events if e[0] == "i"]
    old = [None]
    old_ids = {}
    def remember(c):
        if c not in old_ids:
            old_ids[c] = len(old)
            old.append(c)
    gates = []
    positions = {c: i for i,c in enumerate(inputs)}
    names = {}
    def number(v):
        a = abs(v)
        new = a if a <= bound else names[a]
        return new if v > 0 else -new
    for e in events:
        if e[0] == "e":
            _,v,a,b = e
            assert v > bound and v not in names
            gates.append([number(a),number(b)])
            names[v] = bound+len(gates)
            start = len(inputs)+3*(len(gates)-1)
            for index,cs in enumerate(((-v,a),(-v,b),(v,-a,-b))):
                positions[frozenset(cs)] = start+index
    steps = []
    for e in events:
        if e[0] == "i":
            remember(frozenset(e[1]))
        elif e[0] == "e":
            _,v,a,b = e
            for cs in ((-v,a),(-v,b),(v,-a,-b)):
                remember(frozenset(cs))
        else:
            assert e[0] == "r"
            _,i,j,p = e
            a,b = old[i],old[j]
            assert p in a and -p in b
            out = (a-{p}) | (b-{-p})
            steps.append([positions[a],positions[b],number(p)])
            positions.setdefault(out,len(inputs)+3*len(gates)+len(steps)-1)
            remember(out)
    return n,gates,steps

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    op = gzip.open if args.source.suffix == ".gz" else open
    with op(args.source,"rt") as stream:
        n,gates,steps = convert(json.load(stream))
    with args.output.open("w") as out:
        print(n,len(gates),len(steps),file=out)
        for a,b in gates: print(a,b,file=out)
        for a,b,p in steps: print(a,b,p,file=out)
