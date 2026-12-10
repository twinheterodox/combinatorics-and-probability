"""Exact crossing certificates for fully enumerated (unbounded length) cubic rows."""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cubic_check import ROOT, enumerate_palettes, initial_row_possible
from full_rows import all_rows


RECORD = Path(__file__).with_name("unrestricted-duals.json")
PAIRS = list(combinations_with_replacement(range(8),2))
SPECIAL = ((-1,2,-1,1),(0,1,-1),(1,-1,1))


def swapped(i,j):
    return tuple(sorted((4*(i//4)+j%4,4*(j//4)+i%4)))


def verify(key,rows,y,w):
    assert len(y)==44 and len(w)==9+int(key==SPECIAL)
    assert all(type(v)==int for v in y+w) and min(w)>=0 and max(w)>0
    allowed = set()
    for row in rows:
        counts = Counter(row)
        pairs = Counter(combinations(row,2))
        allowed.update(pairs)
        value = sum(y[i] for i in row) + sum(y[8+k]*pairs[p] for k,p in enumerate(PAIRS))
        prices = [counts[i] for i in range(8)]+[pairs[1,4]]
        if key==SPECIAL:
            prices.append(counts[1]-counts[5])
        assert value >= sum(v*u for v,u in zip(prices,w))

    # Every difference row lives on a clique of the crossed co-occurrence graph.
    # Split repeatable coordinates into n_i=1 and n_i>=2. For the latter
    # verify the signs of every term of the quadratic on the integer orthant.
    coefficient = {(i,j):y[8+PAIRS.index(swapped(i,j))] for i,j in PAIRS}
    for bits in range(1,256):
        support = [i for i in range(8) if bits & (1<<i)]
        if any(swapped(i,j) not in allowed for i,j in combinations(support,2)):
            continue
        loops = [i for i in support if (i,i) in allowed]
        for clipped in product((1,2),repeat=len(loops)):
            n = [int(i in support) for i in range(8)]
            for i,v in zip(loops,clipped):
                n[i] = v
            base = sum(n[i]*y[i] for i in support)
            base += sum(n[i]*n[j]*coefficient[i,j] for i,j in combinations(support,2))
            base += sum(n[i]*(n[i]-1)//2*coefficient[i,i] for i in loops)
            assert base<=0
            free = [i for i in loops if n[i]==2]
            for i in free:
                forward = y[i]+sum(n[j]*coefficient[min(i,j),max(i,j)] for j in support)
                assert forward<=0
            assert all(coefficient[i,j]<=0 for i,j in combinations_with_replacement(free,2))


def propose(key,rows):
    # The published optimizer is only a proposal engine. verify() checks every
    # assertion without trusting that optimizer, its enumeration, or rounding.
    from crossing_certificate import models, find_separator
    data = {"rows":[[i-1 for i in row] for row in sorted(rows) if row!=(0,)]}
    for cap in (1,2):
        plus,minus = models(data,cap)
        witness = find_separator(plus,minus,key==SPECIAL)
        if witness:
            return witness
    return None


def main(generate):
    _,physical = enumerate_palettes()
    short_certificates = {tuple(map(tuple,r["key"])):(r["y"],r["w"])
                          for r in json.loads((ROOT/"crossing-duals.json").read_text())}
    checked_short = 0
    records = {} if generate else {
        tuple(map(tuple,r["key"])):(r["y"],r["w"]) for r in json.loads(RECORD.read_text())}
    assert set(records)<=physical
    outcomes = Counter()
    unresolved = []
    for key in sorted(physical):
        m,c,d = key
        rows = all_rows(m,c,d)
        if key in short_certificates:
            verify(key,{r for r in rows if len(r)<=3},*short_certificates[key])
            checked_short += 1
        if {i for r in rows for i in r} != set(range(8)):
            outcomes["missing type"] += 1
        elif not any(initial_row_possible(row,c,d) for row in rows):
            outcomes["missing initial row"] += 1
        else:
            witness = propose(key,rows) if generate else records.get(key)
            if witness is None:
                unresolved.append(key)
                continue
            verify(key,rows,*witness)
            records[key] = witness
            outcomes["crossing certificate"] += 1
    if not generate:
        assert len(physical) == 159
        assert outcomes == {"missing type":33,"missing initial row":10,"crossing certificate":80}
        assert len(unresolved) == 36
    assert outcomes["crossing certificate"] == len(records)
    assert checked_short == len(short_certificates) == 66
    if generate:
        RECORD.write_text(json.dumps([{"key":k,"y":v[0],"w":v[1]}
                                      for k,v in sorted(records.items())],
                                     separators=(",",":"))+"\n")
    print("Original candidate palettes:",len(physical))
    print("Original short-row crossing certificates verified:",checked_short)
    print("Unrestricted exclusions:",dict(outcomes))
    print("Unresolved palettes:",len(unresolved))
    for k in unresolved:
        print(k)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate",action="store_true")
    main(parser.parse_args().generate)
