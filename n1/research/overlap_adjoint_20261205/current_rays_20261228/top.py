"""Integer checks for Hamiltonian.md, independent of the minimum rank code."""
from collections import Counter
from functools import lru_cache
from itertools import combinations

assert __debug__
# Increasing degree, then increasing first exponent.
ab = [(i, d-i) for d in range(1, 15) for i in range(d+1)]
ix = {a:i for i,a in enumerate(ab)}
deg = list(map(sum, ab))
bit = [1 << i for i in range(len(ab))]
prefix = [0]
for n in deg:
    prefix.append(prefix[-1]+n)


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


@lru_cache(None)
def splits(a,lo):
    # Compute the antisymmetrization from the ordered product of derivatives.
    x,y = a
    z = Counter()
    assert x+y+1 <= max(deg)
    for i in range(1,x+2):
        for j in range(y+1):
            k,l = ix[i,j],ix[x+1-i,y+1-j]
            if k != l and min(k,l) >= lo:
                z[bit[k]|bit[l]] += (1 if k < l else -1)*i*(y+1-j)
    return tuple((p,v) for p,v in z.items() if v)


def single(a):
    return {bit[ix[a]]:1}


def indices(k):
    while k:
        b = k & -k
        yield b.bit_length()-1
        k -= b


def sign(a,b):
    return (-1)**sum(((bit[i]-1)&b).bit_count() for i in indices(a))


def product(a,b):
    c = Counter()
    for i,x in a.items():
        for j,y in b.items():
            if not (i&j):
                c[i|j] += x*y*sign(i,j)
    return {k:v for k,v in c.items() if v}


def differential(z,lo=0):
    out = Counter()
    for w,q in z.items():
        for t,i in enumerate(indices(w)):
            rest = w ^ bit[i]
            for pair,m in splits(ab[i],lo):
                if not rest&pair:
                    out[rest|pair] += (-1)**t*q*m*sign(pair,rest)
    return {k:v for k,v in out.items() if v}


def small():
    for x in [(0,0)]+ab[:54]:
        assert not differential(dict(splits(x,0)))
    f = product(product(single((0,2)),dict(splits((0,0),0))),dict(splits((2,0),0)))
    assert f == {31:2} and not differential(f)
    g = product(single((4,0)),f)
    h = product(g,dict(splits((0,4),0)))
    assert differential(g) == {31|bit[7]|bit[8]:-6}
    assert differential(h) == {511:18}
    print("closed quadratic expressions",55,"lower 2 seven -6 nine 18")


def words(start,r,cost):
    if not r:
        if cost == 0:
            yield 0
        return
    for i in range(start,len(ab)-r+1):
        if prefix[i+r]-prefix[i] > cost:
            break
        for w in words(i+1,r-1,cost-deg[i]):
            yield bit[i]|w


def block(first,b,s,e):
    lo = deg.index(first)
    r = deg.index(b)-lo+s
    minimum = prefix[r+lo]-prefix[lo]
    cost = minimum+e
    assert 0 <= e < b-first and first >= 3
    assert deg[lo+r-1]+e+first-1 <= max(deg)
    n = off = 0
    sources = set()
    for w in words(lo,r,cost):
        v = w.bit_length()-1
        u = next(i for i in range(lo,lo+first+1) if det(ab[i],ab[v]))
        count = det(ab[u],ab[v])
        assert u < v and w&bit[u]
        x = ix[ab[u][0]+ab[v][0]-1,ab[u][1]+ab[v][1]-1]
        out = w ^ bit[u] ^ bit[v] ^ bit[x]
        assert out not in sources and out.bit_count() == r-1
        sources.add(out)
        col = differential({out:1},lo)
        assert col.pop(w) == (-1)**(r-2+((bit[u]-1)&w).bit_count()+r-2)*count
        assert all(deg[k.bit_length()-1] == deg[x] > deg[v] for k in col)
        n += 1
        off += len(col)
    assert n
    return n,off


def triangular():
    total = 0
    for first in (3,4,5):
        for b in range(first+1,8):
            n = off = jobs = 0
            for s in range(b+1):
                for e in range(b-first):
                    if b == 7 and (s not in (0,1,7) or e > 2):
                        continue
                    a,c = block(first,b,s,e)
                    n += a
                    off += c
                    jobs += 1
            print("low",first,"next",b,"blocks",jobs,"pivots",n,"off",off)
            total += n
    return total


def countercheck():
    # At cost c(9)+1 a naive cubic pivot can have another term
    # of no larger top degree. Count such replacements.
    n = 0
    for w in words(0,9,21):
        v = w.bit_length()-1
        for u in range(5,9):
            if w&bit[u] and det(ab[u],ab[v]):
                x = ix[ab[u][0]+ab[v][0]-1,ab[u][1]+ab[v][1]-1]
                out = w ^ bit[u] ^ bit[v] ^ bit[x]
                col = differential({out:1})
                del col[w]
                n += any(deg[k.bit_length()-1] <= deg[v] for k in col)
    assert n
    print("lost triangularity",n)


if __name__ == "__main__":
    small()
    countercheck()
    print("total pivots",triangular())
    print("PASS")
