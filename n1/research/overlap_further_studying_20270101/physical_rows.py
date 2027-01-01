"""Test a scalar covector on all limiting physical list columns over Q."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def add(*ps):
    res = {}
    for p in ps:
        for w, v in p.items():
            res[w] = res.get(w, 0) + v
    return {w:v for w,v in res.items() if v}


def scale(p, n):
    return {w:v*n for w,v in p.items() if n*v}


def monomial(w):
    cs = [u for u in w if u[0] == 'c']
    if len(cs) != len(set(cs)):
        return {}
    return {tuple(sorted(w)): (-1)**sum(u > v for i,u in enumerate(cs) for v in cs[i+1:])}


def mul(p, q):
    return add(*(scale(monomial(w+z), c*d) for w,c in p.items() for z,d in q.items()))


def act(p, direction, spin=False):
    terms = []
    for w, c in p.items():
        for i, (kind, x, y) in enumerate(w):
            a, b = (1, 0) if direction == 1 else (0, 1)
            if spin:
                c0 = y if direction == 1 else x
                if not c0:
                    continue
                a, b = a-b, b-a
            else:
                c0 = 1
            terms.append(scale(monomial(w[:i]+((kind,x+a,y+b),)+w[i+1:]), c*c0))
    return add(*terms)


def scalar(p):
    # Weight zero extremal projector: sum (-1)^j F^j E^j / (j!(j+1)!).
    v = p
    j = 0
    while v:
        j += 1
        v = act(v,1,True)
        z = v
        for _ in range(j):
            z = act(z,2,True)
        p = add(p,scale(z,F((-1)**j, factorial(j)*factorial(j+1))))
    assert not act(p,1,True) and not act(p,2,True)
    return p


B = ('b',0,0)
C1 = ('c',1,0)
C2 = ('c',0,1)
base = dict(B=monomial((B,B)), J=monomial((B,C1)), K=monomial((B,C2)), S=monomial((C1,C2)))
D = dict(B=scale(add(act(base['J'],2),scale(act(base['K'],1),-1)),2),
         J=act(base['S'],1), K=act(base['S'],2), S={})


@lru_cache(None)
def jet(name, x, y):
    p, d = base[name], D[name]
    for axis in [1]*x+[2]*y:
        p, d = act(p,axis), act(d,axis)
    return p, d


def lists(b):
    # Three quadratic factors. The base bidegree includes (1,1) per b.
    starts = dict(B=(2,2,2), J=(2,1,1), K=(1,2,1), S=(1,1,0))
    atoms = [(u,x,y) for u,(i,j,k) in starts.items()
             for x in range(7-i) for y in range(7-j)]
    for w in combinations_with_replacement(atoms, 3):
        if sum(starts[u][2] for u,x,y in w) != b:
            continue
        if any(sum(starts[u][a]+t[a] for u,*t in w) != 6 for a in [0,1]):
            continue
        p,d,sg = {():1},{},1
        for factor in w:
            f,g = jet(*factor)
            d = add(mul(d,f),scale(mul(p,g),sg))
            p = mul(p,f)
            if factor[0] in ('J','K'):
                sg *= -1
        yield w, scalar(p), scalar(d)


def evaluate(p):
    w1 = (B,B,C2,('c',0,3),C1,('c',3,0))
    w2 = (B,('b',0,1),('c',0,2),C1,('c',1,1),('c',2,0))
    return F(3,8)*p.get(w1,0)-F(1,16)*p.get(w2,0)


def pivot(rows, p, d):
    for k,v,w in rows:
        if k in p:
            a = -p[k]
            p,d = add(p,scale(v,a)), add(d,scale(w,a))
    if not p:
        return False,d
    k = min(p)
    c = F(1,p[k])
    rows.append((k,scale(p,c),scale(d,c)))
    return True,d


def dimension(r, b):
    weights = Counter({(0,0,0,0,0):1})
    for even in (1,0):
        for x in range(even,8):
            for y in range(even,7):
                if x+y == 0:
                    continue
                for color in (-1,0,1):
                    updated = weights.copy()
                    for (i,j,n,m,z),count in weights.items():
                        for k in range(1,b+1 if even else 2):
                            key = i+k*x,j+k*y,n+k*even,m+k*(1-even),z+k*color
                            if any(x > limit for x,limit in zip(key,(7,6,b,r))):
                                break
                            updated[key] += count
                    weights = updated
    return sum(s*weights[i,j,b,r,z] for i,j,z,s in
               [(6,6,0,1),(6,6,1,-1),(7,5,0,-1),(7,5,1,1)])


def main():
    dims = [dimension(6-b,b) for b in (3,2,1)]
    assert dims == [47,114,115]
    print("full colour scalar dimensions",dims)
    for b in [3,2]:
        source, target = [],[]
        seen, witness = 0,None
        for label,p,d in lists(b):
            seen += 1
            if b == 3:
                assert not evaluate(d), (label,evaluate(d))
            ok, e = pivot(source,p,d)
            assert ok or not e, "D does not descend on the restricted list space"
            independent, rem = pivot(target,d,p)
            if b == 2 and not independent and evaluate(rem):
                witness = evaluate(rem)
        print("b",b,"listed",seen,"source rank",len(source),"D rank",len(target),"witness",witness)
        if b == 2:
            assert witness == F(3,32) and len(source)-len(target)-incoming == 1
            assert (seen,len(source),len(target)) == (88,6,1)
        else:
            assert (seen,len(source),len(target)) == (62,5,4)
            incoming = len(target)


if __name__ == '__main__':
    main()
