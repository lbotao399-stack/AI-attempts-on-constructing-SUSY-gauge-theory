"""SU(2) relative jet charge. Exact fan sum and an optional first lowering map.

A polynomial is a dict from canonical tuples of (label, d1, d2) to rationals.
The only nonperturbative term provided here is a normalized chain representative
of one arrow. Its physical coefficient is an input. See quantum-q.md.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "overlap_bf_quadratic_jets_20261229"))
from fans import allocation

COLORS = ("e12", "e21", "h1")
DUAL = {"e12":("e21",1), "e21":("e12",1), "h1":("h1",F(1,2))}
BR = {}
for i,j,k,c in [("h1","e12","e12",2),("h1","e21","e21",-2),("e12","e21","h1",1)]:
    BR[i,j] = k,c
    BR[j,i] = k,-c


def canonical(word):
    odd = [x for x in word if x[0][0] == "c"]
    if len(odd) != len(set(odd)):
        return (),0
    return tuple(sorted(word)),(-1)**sum(x > y for i,x in enumerate(odd) for y in odd[i+1:])


def plus(*terms):
    result = defaultdict(int)
    for factor,p in terms:
        for w,c in p.items():
            result[w] += factor*c
    return {w:c for w,c in result.items() if c}


def label_vector(label, incoming):
    # c is upper, b is dual. Pair inputs against the independent components.
    c = label[1:]
    return DUAL[c] if (label[0]=="c") == incoming else (c,1)


@lru_cache(None)
def colors(path):
    ghost = any(u[0]=="c" for u in path)
    channels = [("c","c",-1)] if ghost else [("b","c",1),("c","b",-1)]
    terms = []
    for left,right,sg in channels:
        for d in COLORS:
            a,c = label_vector(left+d,False)
            for label in path:
                x,f = label_vector(label,True)
                if (x,a) not in BR:
                    break
                a,k = BR[x,a]
                c *= k*f
            else:
                # The right endpoint is paired with the last commutator by tr.
                e,f = DUAL[a] if right == "c" else (a,1)
                terms.append((left+d,right+e,sg*F(c)/f))
    return terms


def orders(active):
    """Path orders with their labelled multiplicity, without duplicate walks."""
    counts = Counter(active)
    multiplicity = 1
    for v in counts.values():
        multiplicity *= factorial(v)

    def visit(prefix):
        if len(prefix)==len(active):
            yield prefix,multiplicity
        else:
            for label in counts:
                if counts[label]:
                    counts[label] -= 1
                    yield from visit(prefix+(label,))
                    counts[label] += 1
    yield from visit(())


@lru_cache(16384)
def active_word(active):
    if sum(l[0]=="c" for l,_,_ in active)>1:
        return {}
    n = len(active)-1
    r,t = sum(i for _,i,_ in active),sum(j for _,_,j in active)
    result = defaultdict(int)
    for order,multiplicity in orders(active):
        path = colors(tuple(l for l,_,_ in order))
        if not path:
            continue
        for (i,j),v in allocation(tuple((x,y) for _,x,y in order)).items():
            for k in range(n+1):
                weight = F((-1)**(n+1+k)*comb(n,k)*multiplicity,2)*v
                for left,right,factor in path:
                    key,sg = canonical(((left,i+n-k,j+k),(right,r-i+k,t-j+n-k)))
                    if sg:
                        result[key] += sg*weight*factor
    return {w:c for w,c in result.items() if c}


def fan(n,p):
    """Order n, retaining constant ghosts until after invariant cancellations."""
    if n < 0:
        raise ValueError(n)
    result = defaultdict(int)
    for w,c in p.items():
        nb = sum(l[0]=="b" for l,_,_ in w)
        for ghost in [None,*range(nb,len(w))]:
            size = n+1 if ghost is None else n
            sign = 1 if ghost is None else (-1)**(ghost-nb)
            for picked in combinations(range(nb),size):
                ids = picked if ghost is None else picked+(ghost,)
                rest = tuple(x for i,x in enumerate(w) if i not in ids)
                for pair,d in active_word(tuple(w[i] for i in ids)).items():
                    key,sg = canonical(pair+rest)
                    if sg:
                        result[key] += sg*sign*c*d
    return {w:c for w,c in result.items() if c}


def rotation(p,axis):
    out = defaultdict(int)
    for w,c in p.items():
        for i,(label,r,t) in enumerate(w):
            m = (t,r)[axis]
            if not m:
                continue
            d = (1,-1)[axis]
            word,s = canonical(w[:i]+((label,r+d,t-d),)+w[i+1:])
            if s:
                out[word] += s*c*m
    return {w:c for w,c in out.items() if c}


def scalar(p):
    """Project the (5,5) weight to opposite-spin zero."""
    y = dict(p)
    out = dict(p)
    for j in range(1,6):
        y = rotation(y,0)
        z = y
        for _ in range(j):
            z = rotation(z,1)
        out = plus((1,out),(F((-1)**j,factorial(j)*factorial(j+1)),z))
    return out


def grade(w):
    b = sum(l[0]=="b" for l,_,_ in w)
    return b+sum(i for _,i,_ in w), b+sum(j for _,_,j in w), len(w)-b


CARTAN = (("bh1",0,0),("ch1",0,1),("ch1",0,2),("ch1",1,0),("ch1",1,1),("ch1",2,0))
MIXED = (("be12",0,0),("be21",0,0),("ce12",0,1),("ce12",1,0),("ce21",0,1),("ce21",1,1),("ch1",1,0))
REPEATED = (("be12",0,0),("be12",0,0),("ce12",0,1),("ce12",0,2),("ce12",1,0),("ce21",1,0),("ch1",1,0))


def partner_dual(p):
    """Return coefficients of 1 and h, with h the stored Q-BPS loop variable."""
    z = scalar({w:c for w,c in p.items() if grade(w)==(5,5,5)})
    return -F(z.get(CARTAN,0),60), F(z.get(REPEATED,0)-z.get(MIXED,0),10)


def validate(p):
    for w in p:
        if canonical(w)!=(w,1):
            raise ValueError("Noncanonical word or repeated odd letter")
        for label,i,j in w:
            if type(i) is not int or type(j) is not int:
                raise ValueError("Jet indices must be integers")
            if label not in {k+l for k in ("b","c") for l in COLORS} or min(i,j)<0:
                raise ValueError("Bad jet")
            if not i+j and label.startswith("c"):
                raise ValueError("Undifferentiated ghost")


def action(p, target=None):
    """Finite dict keyed by (power of arrow coefficient, power of h).

    If target is absent only the perturbative differential is returned.
    Pass the pinned C2 polynomial triple to turn on the normalized arrow.
    """
    validate(p)
    bound = max((sum(u[0][0]=="b" for u in w) for w in p),default=0)
    out = {}
    for n in range(bound+1):
        z = plus(((-2)**n,fan(n,p)))
        if n == 0 and any(l.startswith("c") and i+j==0 for w in z for l,i,j in w):
            raise ValueError("The input is not a colour singlet")
        if z:
            out[0,n] = z
    if target is not None:
        for i,a in enumerate(partner_dual(p)):
            if a:
                for j,x in enumerate(target):
                    key = (1,i+j)
                    out[key] = plus((1,out.get(key,{})),(a,x))
    return {k:z for k,z in out.items() if z}


def iterate(series, target=None):
    result = {}
    for (a,n),p in series.items():
        for (b,m),v in action(p,target).items():
            key = (a+b,n+m)
            result[key] = plus((1,result.get(key,{})),(1,v))
    return {k:z for k,z in result.items() if z}


def read_polynomial(data):
    """Input records [coefficient, [[label, d1, d2], ...]] in exterior order."""
    out = defaultdict(F)
    for c,w in data:
        key,sg = canonical(tuple(tuple(x) for x in w))
        if sg:
            out[key] += sg*F(c)
    p = {w:c for w,c in out.items() if c}
    validate(p)
    return p


def terms(p):
    return [[str(c),w] for w,c in sorted(p.items())]


def main():
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",type=Path,help="JSON records for a colour invariant")
    ap.add_argument("--first-arrow",action="store_true",help="Include a formal indeterminate k multiplying X times the dual of P")
    ap.add_argument("--check-square",action="store_true")
    ns = ap.parse_args()
    p = read_polynomial(json.loads(ns.input.read_text()))
    target = None
    if ns.first_arrow:
        print('Formal rank-one model only. k is unspecified. See AUDIT.md.', file=sys.stderr)
        target = [read_polynomial(z) for z in json.loads((HERE/"x.json").read_text())]
    y = action(p,target)
    if ns.check_square and iterate(y,target):
        raise ArithmeticError("Square did not vanish on the input")
    print(json.dumps([{"k":k,"h":h,"terms":terms(z)} for (k,h),z in sorted(y.items())]))


if __name__=="__main__":
    main()
