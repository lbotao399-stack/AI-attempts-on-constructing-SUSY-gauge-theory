"""Two independent exact calculations of (3) and the old-occurrence counts.

Finite scalar test only. Keep support unions and sum the old cover counts,
even for repeated occurrences inside logarithms and excluded clusters.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial
import json

D = 5
# (support, number of inherited E entries, number of inherited K entries,
#   compulsory seed count, sum of inherited covers, activity)
# Label 2 is a K occurrence forcing a fine seed at an unflagged output.
# Label 3 has no surviving endpoints but its record includes the distant side.
atoms = [(1,1,0,0,1,Q(3,5)), (3,0,0,0,0,Q(-2,7)),
         (6,0,1,1,2,Q(1,9)), (20,1,0,0,4,Q(-1,11))]
zero = (0,0,0,0,0,0)
unit = {zero:Q(1)}
# Keys: total degree, union, p, q, total seeds, N.


def add(a,b,k=Q(1)):
    r = defaultdict(Q,a)
    for i,x in b.items():
        r[i] += k*x
    return {i:x for i,x in r.items() if x}


def mul(a,b):
    r = defaultdict(Q)
    for (i,s,p,q,u,t),x in a.items():
        for (j,h,v,w,z,y),c in b.items():
            if i+j <= D:
                r[i+j,s|h,p+v,q+w,u+z,t+y] += x*c
    return {i:x for i,x in r.items() if x}


def series(a, expo):
    b = a if expo else add(a,unit,-1)
    power = unit
    total = unit if expo else {}
    for i in range(1,D+1):
        power = mul(power,b)
        total = add(total,power,Q(1,factorial(i)) if expo else Q((-1)**(i-1),i))
    return total


def gas(blocked):
    out = unit
    for n in range(1, len(atoms)+1):
        for group in combinations(atoms,n):
            used, term = blocked,unit
            for s,p,q,u,y,w in group:
                if s&used:
                    break
                used |= s
                term = mul(term,{(1,s,p,q,u,y):w})
            else:
                out = add(out,term)
    return out


def connected_by_graphs():
    # Direct alternating connected graph sum on ordered repeated labels.
    sums = defaultdict(Q)
    for n in range(1,D+1):
        for ids in product(range(len(atoms)),repeat=n):
            supports = [atoms[i][0] for i in ids]
            edges = [(i,j) for i,j in combinations(range(n),2)
                     if supports[i]&supports[j]]
            if len(edges)<n-1:
                continue
            connected = 0
            for k in range(n-1,len(edges)+1):
                for subset in combinations(edges,k):
                    reach = {0}
                    for _ in range(n-1):
                        for i,j in subset:
                            if i in reach or j in reach:
                                reach.update([i,j])
                    connected += (-1)**k*(len(reach)==n)
            if connected:
                term = unit
                for j in ids:
                    s,p,q,u,y,w = atoms[j]
                    term = mul(term,{(1,s,p,q,u,y):w})
                key, = term
                sums[key] += term[key]*Q(connected,factorial(n))
    return {i:x for i,x in sums.items() if x}


def main():
    raw = series(gas(0),False)
    assert connected_by_graphs() == raw
    assert series(raw,True) == gas(0)
    assert all(not q or u for d,s,p,q,u,y in raw)
    assert all(y>=p+2*q for d,s,p,q,u,y in raw)
    # Selected original owners here have disjoint supports at 1,4.
    a,b=1,4
    corrections = {key:-x for key,x in raw.items() if key[1]&(a|b)}
    restored = mul(gas(0),series(corrections,True))
    assert restored == gas(a|b)
    wrong = {key:-x*(int(bool(key[1]&a))+int(bool(key[1]&b)))
             for key,x in raw.items() if key[1]&(a|b)}
    assert mul(gas(0),series(wrong,True)) != restored
    assert series(restored,False) == add(raw,corrections)
    # Logarithmic derivative by one distinguished old occurrence
    # vs. increment of the entire truncated series, in a dual number.
    deriv = {key:x*key[3] for key,x in raw.items() if key[3]}
    lift = mul(gas(0),deriv)
    direct = {key:x*key[3] for key,x in gas(0).items() if key[3]}
    assert direct == lift
    # A distant raw occurrence never reenters a component omitting bit 16.
    full = atoms.pop()
    small = series(gas(0),False)
    atoms.append(full)
    assert {key:x for key,x in raw.items() if not key[1]&16} == small
    assert raw[5,1,5,0,0,5] == Q(3,5)**5/5
    print(json.dumps(dict(exclusion_differences=len(add(corrections,wrong,-1)),
        order=D,log_records=len(raw),q_response=len(deriv),survivors=len(small),
        repeated=str(raw[5,1,5,0,0,5])),sort_keys=True,separators=(",",":")))


if __name__ == "__main__":
    main()
