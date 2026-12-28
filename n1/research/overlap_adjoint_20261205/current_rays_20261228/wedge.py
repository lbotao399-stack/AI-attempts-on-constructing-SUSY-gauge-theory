"""An independent wedge calculation in bidegree (14,14).

Python 3.10+, standard library only. The input block schedule is public data
from Ten ordinary currents. Runs the exterior boundary on sorted triples,
forms one joint Gram Laplacian, uses spin coupling maps on inputs and keeps
only provably complete parts of rows. No project imports or random choices.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations, groupby, product
from math import comb, gcd, prod
import sys

if not __debug__:
    raise RuntimeError("assertions required")

P = 65521
assert all(P % k for k in range(2, 257))


@cache
def invert(x):
    return pow(x, -1, P)


def mod(x):
    return x.numerator * invert(x.denominator % P) % P


def tri(n):
    return n*(n+1)//2


ORDER = {
    10: (82,81,80,73,66,77,69,71,78,76,68,67,75,74,65,79,70,72,26,47,
         51,59,57,54,53,52,48,50,45,64,62,28,10,63,61,32,17,35,12,44,
         25,49,46,40,20,42,23,60,30,11,34,33,14,18,56,55,58,16,37,41,
         39,22,21,19,38,9,29,36,13,27,0,31,15,3,43,24,2,1,8,6,5,7,4),
    11: (1,0)
}


@cache
def configs(r):
    # Canonical configuration IDs: lexicographic in a list of
    # (total order, second coordinate, occupation).
    axes = sorted((x+y, y) for x in range(15) for y in range(15) if gcd(x, y) == 1)
    low = [0]
    for k in range(1, r+1):
        low.append(sum(sorted(d*i for d, b in axes for i in range(1, k+1))[:k]))

    @cache
    def enum(a, b, k, pos):
        if k == 0:
            return ((),) if a == b == 0 else ()
        if a+b < low[k]:
            return ()
        out = []
        for i in range(pos, len(axes)):
            d, y = axes[i]
            if k*d > a+b:
                break
            x = d-y
            for s in range(1, k+1):
                u, v = a-x*tri(s), b-y*tri(s)
                if min(u, v) < 0:
                    break
                if u+v >= low[k-s]:
                    for rest in enum(u, v, k-s, i+1):
                        out.append((((x, y),s),)+rest)
        return tuple(out)
    data = tuple(tuple(sorted(g)) for g in enum(14,14,r,0))
    enum.cache_clear()
    assert len(set(data)) == len(data) == {11:2, 10:83, 9:489}[r]
    return data


def spin(g):
    return tuple(s for ray, s in g)


@cache
def paths(degrees):
    """Contraction counts. At each step expose old+new-2*count spinor indices."""
    states = [((), 0)]
    for d in degrees:
        states = [(u+(c,), h+d-2*c) for u,h in states for c in range(min(d,h)+1)]
    return tuple(u for u,h in states if h == 0)


@cache
def probes(spins):
    return paths(tuple(2*i for i in spins))


@cache
def cg(h, d, c, i, j):
    """One intertwiner, in monomial coordinates. A negative final exponent is zero."""
    t = i+j-c
    f = h+d-2*c
    if not (0 <= i <= h and 0 <= j <= d and 0 <= t <= f):
        return 0
    a = sum((-1)**k * comb(c,k)*comb(h-c,i-k)*comb(d-c,j-c+k)
            for k in range(c+1) if i>=k and j>=c-k)
    return a*invert(comb(f,t) % P) % P


@cache
def source_row(spins, u):
    assert len(spins) == len(u) and sum(spins) == sum(u)
    row = []
    for ix, counts in enumerate(probes(spins)):
        h = i = 0
        value = 1
        for s, j, c in zip(spins, u, counts):
            value = value*cg(h,2*s,c,i,j) % P
            if not value:
                break
            h += 2*s-2*c
            i += j-c
        if value:
            assert h == i == 0
            row.append((ix, value))
    return tuple(row)


def index(ray, n):
    return ray[0]*n, ray[1]*n


def shape_word(g):
    return tuple((ray,j) for ray,s in g for j in range(1,s+1))


@cache
def slope_data(w):
    return tuple((u,n) for u,n,_ in w)


def norm2(u):
    return (2,1,2)[u]


def merge_ray(a,b):
    x,y = a[0]+b[0], a[1]+b[1]
    d = gcd(x,y)
    return (x//d, y//d), d


def orientation(word):
    return (-1)**sum(a>b for a,b in combinations(word,2))


def boundary(w, same):
    # Bring i,j in front, then insert the new current in its sorted place.
    for i,j in combinations(range(len(w)),2):
        r,a,x = w[i]
        s,b,y = w[j]
        if (r==s) != same or x==y:
            continue
        direction,n = (r,a+b) if same else merge_ray(index(r,a), index(s,b))
        z = (direction,n,x+y-1)
        rest = w[:i]+w[i+1:j]+w[j+1:]
        if z in rest:
            continue
        sign = (-1)**(i+j-1+sum(t<z for t in rest))
        yield tuple(sorted(rest+(z,))), sign*(y-x)


@cache
def split(w):
    out = defaultdict(Q)
    for k,(r,n,z) in enumerate(w):
        for a in range(1,n//2+1):
            b = n-a
            for x in range(3):
                y = z+1-x
                if not 0 <= y <= 2 or x==y or (a==b and x>y):
                    continue
                expanded = w[:k]+((r,a,x),(r,b,y))+w[k+1:]
                if len(set(expanded)) != len(expanded):
                    continue
                coeff = Q((y-x)*norm2(z), norm2(x)*norm2(y))
                out[tuple(sorted(expanded))] += (-1)**k * orientation(expanded) * coeff
    return tuple((t,n) for t,n in out.items() if n)


def laplacian(w):
    data = defaultdict(Q)
    for t,c in split(w):
        for y,v in boundary(t, True):
            data[y] += c*v
    for t,c in boundary(w, True):
        for y,v in split(t):
            data[y] += c*v
    return {v:c for v,c in data.items() if c}


def weight(w):
    return tuple(sum(t[2] for t in a) for _,a in groupby(w, lambda t:t[0]))


def polar(w):
    d = 1
    for _,a in groupby(w, lambda t:t[0]):
        group = list(a)
        if [t[1] for t in group] != list(range(1,len(group)+1)):
            return 0
        d *= comb(2*len(group),sum(t[2] for t in group))
    return Q(prod(comb(2,t[2]) for t in w),d)


def rational_inverse(rows):
    n = len(rows)
    a = [list(map(Q,row))+[Q(i==j) for j in range(n)] for i,row in enumerate(rows)]
    for k in range(n):
        i = next(i for i in range(k,n) if a[i][k])
        a[i],a[k] = a[k],a[i]
        a[k] = [x/a[k][k] for x in a[k]]
        for j in range(n):
            if j!=k and a[j][k]:
                c = a[j][k]
                a[j] = [u-c*v for u,v in zip(a[j],a[k])]
    return [v[n:] for v in a]


@cache
def homotopy(sheet, wt):
    """On each small multidegree invert L+IP in Q, then act by d0*."""
    words = []
    for colors in product(range(3),repeat=len(sheet)):
        t = tuple(e+(u,) for e,u in zip(sheet,colors))
        if tuple(sorted(set(t))) == t and weight(t)==wt:
            words.append(t)
    assert 0 < len(words) <= 19
    mat = []
    # Store matrix rows for input words.
    for t in words:
        col = laplacian(t)
        assert col.keys() <= set(words)
        mat.append([col.get(v,0)+polar(v) for v in words])
    inv = rational_inverse(mat)
    out = {}
    for t,row in zip(words,inv):
        h = defaultdict(Q)
        for v,a in zip(words,row):
            if a:
                for y,b in split(v):
                    h[y] += a*b
        out[t] = tuple((y,mod(b)) for y,b in h.items() if b)
    return out


@cache
def local_split(w):
    # Directions only distinguish and order rays in the d0 calculation.
    distinct = sorted({r for r,n,x in w})
    sub = {r:i for i,r in enumerate(distinct)}
    t = tuple((sub[r],n,x) for r,n,x in w)
    h = homotopy(slope_data(t),weight(t))[t]
    return tuple((tuple((distinct[i],n,x) for i,n,x in u),c) for u,c in h)

@cache
def chords(sheet):
    return tuple(index(r,k) for r,k in sheet)


def loss(vectors, target, edge):
    a,b = edge
    return sum(abs(a*y-b*x) for x,y in vectors)-sum(abs(a*y-b*x) for x,y in target)


def region(src,dst):
    t,u = map(lambda v:chords(shape_word(v)),(src,dst))
    rays = sorted(set(dict(src))|set(dict(dst)),key=lambda a:Q(a[0],sum(a)))
    gaps = [loss(t,u,b) for b in rays]
    if min(gaps)<0:
        return None
    active = set()
    for j in range(len(rays)-1):
        if gaps[j]+gaps[j+1]:
            active.update(rays[j:j+2])
    assert [(r,s) for r,s in src if r not in active]==[(r,s) for r,s in dst if r not in active]
    return frozenset(active)


@cache
def local_kernel(src,dst):
    """First-next merger, joint Hodge split, then recurse to target."""
    target = shape_word(dst)
    base = shape_word(src)
    assert 2 <= len(base) <= 5 and len(target)+1 == len(base)

    @cache
    def possible(sheet):
        a,b = chords(sheet),chords(target)
        return all(loss(a,b,l)>=0 for l,k in sheet+target)

    @cache
    def down(w):
        answer = defaultdict(int)
        for v,c in boundary(w,False):
            y = slope_data(v)
            if y == target:
                answer[weight(v)] += c
            elif possible(y):
                for z,d in local_split(v):
                    for u,k in down(z):
                        answer[u] -= c*d*k
        return tuple((u,c%P) for u,c in answer.items() if c%P)

    dest = defaultdict(lambda:defaultdict(int))
    for xs in product(range(3),repeat=len(base)):
        t = tuple(v+(x,) for v,x in zip(base,xs))
        factor = mod(polar(t))
        a = weight(t)
        for b,c in down(t):
            dest[b][a] += factor*c
    down.cache_clear()
    possible.cache_clear()
    return {b:tuple((a,n%P) for a,n in u.items() if n%P) for b,u in dest.items()}


def peel(g, active):
    moving = tuple((r,s) for r,s in g if r in active)
    sign = (-1)**sum(s*t for r,s in moving for q,t in g if q not in active and q<r)
    return moving,sign


def rows_for(src,dst,active):
    a,x = peel(src,active)
    b,y = peel(dst,active)
    table = local_kernel(a,b)
    src_spin = spin(src)
    for probe in probes(spin(dst)):
        fixed = dict(zip((r for r,s in dst),probe))
        new = tuple(fixed[r] for r,s in b)
        out = defaultdict(int)
        for old,c in table.get(new,()):
            fixed.update((r,z) for (r,s),z in zip(a,old))
            u = tuple(fixed[r] for r,s in src)
            for k,n in source_row(src_spin,u):
                out[k] += c*n
        yield {k:(x*y*n)%P for k,n in out.items() if n%P}


def certify(length):
    inputs = configs(length)
    assert sorted(ORDER[length]) == list(range(len(inputs)))
    inputs = [inputs[i] for i in ORDER[length]]
    outputs = configs(length-1)
    start = [0]
    for v in inputs:
        start.append(start[-1]+len(probes(spin(v))))
    expected = {11:58,10:2247,9:14288}
    assert start[-1] == expected[length]
    assert sum(len(probes(spin(g))) for g in outputs) == expected[length-1]
    jobs = []
    for j,v in enumerate(outputs):
        left = 0
        work = []
        for i,w in enumerate(inputs):
            active = region(w,v)
            if active is None:
                continue
            if sum(s for r,s in w if r in active)>5:
                work.clear()
                left = start[i+1]
            else:
                work.append((i,active))
        if work:
            jobs.append((left,j,work))
    # Save only pivots, known parts and the respective initial cuts.
    pivots = {}
    used = Counter()
    count = 0
    digest = sha256()
    for left,j,work in sorted(jobs):
        v = outputs[j]
        cols = []
        for i,active in work:
            used[sum(s for r,s in inputs[i] if r in active)] += 1
            cols.append((start[i],rows_for(inputs[i],v,active)))
        for z in range(len(probes(spin(v)))):
            a = {k+l:c for l,G in cols for k,c in next(G).items()}
            count += 1
            assert min(a,default=left) >= left
            while a:
                idx = max(a)
                scale = a[idx]
                if idx not in pivots:
                    pivots[idx] = left, {k:c*invert(scale)%P for k,c in a.items()}
                    digest.update(f"{j} {z} {left} {idx} {scale}\n".encode("ascii"))
                    break
                lo,b = pivots[idx]
                assert lo <= left
                for k,c in b.items():
                    if k >= left:
                        d = (a.get(k,0)-scale*c) % P
                        if d:
                            a[k] = d
                        else:
                            a.pop(k,None)
    print("length",length,"domain",start[-1],"active",sorted(used.items()),
          "read",count,"pivots",len(pivots),flush=True)
    print("pivot digest",digest.hexdigest(),flush=True)
    return len(pivots)


if __name__ == "__main__":
    print("wedge characteristic",P,flush=True)
    incoming = certify(11)
    outgoing = certify(10)
    print("joint rational inverses",homotopy.cache_info().currsize)
    print("cohomology upper",2247-incoming-outgoing,flush=True)
    assert (incoming,outgoing)==(58,1971)
    print("PASS")
