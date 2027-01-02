"""Evaluate the centered equations on undivided exterior polynomials, at all ranks."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from matrix import add, scale, ident, kron, mul, parity, tr
from finite import exterior
from charged import wedge
from channels import chir, c


slots = tuple(range(4))
unit = ident(4)
cinv = scale(c,-1)
words = [w for k in range(5) for w in combinations(slots,k)]


def centered(d):
    raw = exterior(mul(c,d), unit)
    for i,j in combinations(slots,2):
        if cinv[i][j]:
            raw = wedge({0:1,(1<<i)|(1<<j):-cinv[i][j]},raw)
    def value(word):
        if len(set(word)) < len(word):
            return 0
        return parity(word)*raw.get(sum(1<<i for i in word),0)
    return value


def delete(w):
    for k,i in enumerate(w):
        yield (-1)**k,i,w[:k]+w[k+1:]


def contractions(d):
    value = centered(d)
    h = mul(add(unit,scale(d,-1)),cinv)
    for i,w in product(slots, words):
        assert sum(d[i][j]*value((j,)+w) for j in slots) == sum(
            s*h[i][j]*value(x) for s,j,x in delete(w))


def response(d,dot):
    value = centered(d)
    # A four-slot Berezin integral has degree at most two in dot.
    hi = centered(add(d,dot))
    lo = centered(add(d,scale(dot,-1)))
    a,b = mul(c,dot),mul(dot,cinv)
    assert tr(a)==scale(a,-1) and tr(b)==scale(b,-1)
    def kterm(w):
        return (sum(dot[j][j] for j in slots)*value(w)-sum(
            a[i][j]*value((i,j)+w) for i,j in product(slots,repeat=2)))*Q(1,2)
    def variation(w,right):
        first = -sum(s*dot[i][j]*value((j,)+rest+right)
                     for s,i,rest in delete(w) for j in slots)
        second = sum(s*t*b[i][j]*value(last+right)
                     for s,j,rest in delete(w) for t,i,last in delete(rest))*Q(1,2)
        return first+second
    count = [0,0,0]
    for p,y in product(words,repeat=2):
        w = p+y
        change = Q(1,2)*(hi(w)-lo(w))
        direct = kterm(w)+variation(w,())
        assert change == direct
        cross = (-1)**len(p)*sum(s*t*b[i][j]*value(r+z)
                              for s,i,r in delete(p) for t,j,z in delete(y))
        tail = -sum(s*dot[i][j]*value(p+(j,)+r)
                    for s,i,r in delete(y) for j in slots)
        double = Q(1,2)*sum(s*t*b[i][j]*value(p+last)
                    for s,j,r in delete(y) for t,i,last in delete(r))
        assert kterm(w)+variation(p,y)+tail+cross+double == direct
        count[0] += 1
        count[1] += bool(cross)
        count[2] += bool(double)
    return count

if __name__=='__main__':
    matrices = [unit, scale(unit,0),
                scale(add(unit,chir),Q(1,2)),scale(add(unit,scale(chir,-1)),Q(1,2)),
                kron([[Q(9,25),Q(12,25)],[Q(-12,25),Q(9,25)]],ident(2))]
    counts = []
    for d in matrices:
        contractions(d)
        for i,j in combinations(slots,2):
            a = scale(unit,0)
            a[i][j],a[j][i] = 1,-1
            counts.append(response(d,mul(cinv,a)))
    total,crosses,doubles = map(sum,zip(*counts))
    assert not centered(matrices[2])(()) and centered(matrices[2])((2,3))
    assert min(crosses,doubles)>0
    print(total,'polynomial variations,',crosses,'nonzero mixed and',doubles,'nonzero double deletions')
