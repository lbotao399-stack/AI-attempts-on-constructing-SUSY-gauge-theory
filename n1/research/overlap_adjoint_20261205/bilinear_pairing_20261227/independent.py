"""Independent finite check. Ordinary jets, joint raising kernel, no external data."""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt

P = 1009
assert all(P % i for i in range(2, isqrt(P) + 1))
cache = lru_cache(None)


def add(row, key, x):
    y = row.get(key, 0) + x
    if y:
        row[key] = y
    else:
        row.pop(key, None)


def eliminate(row, basis):
    """Insert sparse row with minimum pivot. All input dictionaries disposable."""
    while row:
        k = min(row)
        c = row[k] % P
        if not c:
            del row[k]
            continue
        if k not in basis:
            inv = pow(c, -1, P)
            basis[k] = {j: (x * inv) % P for j, x in row.items() if x % P}
            return True
        for j, v in basis[k].items():
            z = (row.get(j, 0) - c * v) % P
            if z:
                row[j] = z
            else:
                row.pop(j, None)
    return False


# A jet is (kind, order, plus count, color weight), kind 0 for c, 1 for b.
@cache
def slots(t, d):
    return tuple((t, d, i, a) for i in range(d+1) for a in (-1, 0, 1))


def canonical(seq):
    odd = [v for v in seq if v[0] == 0]
    if len(set(odd)) < len(odd):
        return (), 0
    return tuple(sorted(seq)), (-1)**sum(x > y for x, y in combinations(odd, 2))


def sub(seq, op, odd=False):
    out = {}
    sign = 1
    for pos, v in enumerate(seq):
        for coeff, piece in op(*v):
            term, s = canonical(seq[:pos]+piece+seq[pos+1:])
            if s:
                add(out, term, coeff*sign*s)
        if odd and v[0] == 0:
            sign = -sign
    return out


def color(t,d,i,a):
    if a < 1:
        yield 1-a, ((t,d,i,a+1),)


def spin(t,d,i,a):
    if i < d:
        yield d-i, ((t,d,i+1,a),)


# Equivariant color embedding V1 into exterior-square V1 on a weight basis.
@cache
def delta(t,d,i,a):
    x,y,u = {1:(1,0,2), 0:(1,-1,1), -1:(0,-1,2)}[a]
    out = []
    for h in range(i+1):
        for j in range(d-i+1):
            r = h+j
            if r == 0 or (r == d and t == 0):
                continue
            coeff = comb(i,h)*comb(d-i,j)*u
            out.append((coeff, ((0,r,h,x),(t,d-r,i-h,y))))
            if t:
                out.append((-coeff, ((0,r,h,y),(1,d-r,i-h,x))))
    return tuple(out)


def apply(poly, op=delta):
    result = {}
    for mon,x in poly.items():
        for z,y in sub(mon,op,op is delta).items():
            add(result,z,x*y)
    return result


def identities():
    tested = 0
    for t in (0,1):
        for d in range(1-t, 15-2*t):
            for v in slots(t,d):
                pol = {(v,):1}
                im = apply(pol)
                assert not apply(im)
                for g in (color,spin):
                    assert apply(im,g) == apply(apply(pol,g))
                tested += 1
    print('Integral generator identities',tested)


def partition(s, n, low, odd):
    if n == 0:
        if s == 0:
            yield ()
        return
    for t in range(low,s//n+1):
        for tail in partition(s-t,n-1,t,odd):
            if not odd or tail.count(t) < 3*(t+1):
                yield (t,)+tail


def patterns(N,r,k):
    for i in range(r,N-2*k+1):
        for c in partition(i,r,1,True):
            for b in partition(N-2*k-i,k,0,False):
                yield tuple(Counter([(0,d) for d in c]+[(1,d) for d in b]).items())


@cache
def bucket(t,d,m):
    choices = combinations_with_replacement if t else combinations
    by_weight = defaultdict(list)
    for term in choices(slots(t,d),m):
        by_weight[sum(v[3] for v in term),sum(2*v[2]-v[1] for v in term)].append(term)
    return by_weight


def weights(pat):
    tabs = [bucket(t,d,m) for (t,d),m in pat]
    chars = [{(0,0):1}]
    for tab in tabs:
        stage = defaultdict(int)
        for (x,y),v in chars[-1].items():
            for (u,z),terms in tab.items():
                stage[x+u,y+z] += v*len(terms)
        chars.append(stage)
    m = chars[-1]
    count = m[0,0]-m[1,0]-m[0,2]+m[1,2]
    assert count >= 0
    def walk(i,x,y):
        if i == 0:
            assert x == y == 0
            yield ()
            return
        for (u,v),terms in tabs[i-1].items():
            if chars[i-1].get((x-u,y-v)):
                for prefix in walk(i-1,x-u,y-v):
                    for tail in terms:
                        yield prefix+tail
    return count, walk(len(tabs),0,0)


def kernel(pat):
    count, gen = weights(pat)
    if not count:
        return
    mons = list(gen)
    equations = defaultdict(dict)
    for j, m in enumerate(mons):
        for g in (spin,color):
            for dest, u in sub(m,g).items():
                equations[g,dest][j] = u
    piv = {}
    for eq in sorted(equations.values(),key=len):
        eliminate(eq,piv)
    assert len(mons)-len(piv)==count, (pat,count,len(mons),len(piv))
    for k in range(len(mons)):
        if k in piv:
            continue
        x = {k:1}
        for j in sorted(piv, reverse=True):
            if j < k:
                u = -sum(v*x.get(i,0) for i,v in piv[j].items()) % P
                if u:
                    x[j] = u
        v = {mons[j]:u for j,u in x.items()}
        for g in (spin,color):
            assert not any(y%P for y in apply(v,g).values())
        yield v


@cache
def block(N,r,k):
    if r<0 or r+2*k>N:
        return 0,0
    cols = {}
    size = 0
    for pat in patterns(N,r,k):
        for singlet in kernel(pat):
            size += 1
            image = apply(singlet)
            eliminate(image,cols)
    assert size >= len(cols)
    return size,len(cols)


def ranks():
    print('N r [dimension, incoming, outgoing] by k')
    for N,rs in ((6,(1,2,3)),(8,(4,)),(10,(4,5,6)),(14,(8,9,10)),(18,(12,))):
        for r in rs:
            data = []
            for k in range(1+(N-r)//2):
                if N==18:
                    dim = sum(weights(p)[0] for p in patterns(N,r,k))
                    assert dim==0
                    data.append((0,0,0))
                    continue
                d,out = block(N,r,k)
                inc = block(N,r-1,k)[1] if d else 0
                assert d >= inc+out
                if d > inc+out:
                    assert d == inc+out+1 and (N,r,k) in ((6,2,2),(8,4,0),(10,5,1))
                data.append((d,inc,out))
            print(N,r,data)
    assert block(6,1,2)[0]==1 and block(6,3,2)[0]==0
    assert block(10,4,1)==(36,16) and block(10,3,1)[1]==20 and block(10,6,1)[0]==5


# Explicit Cartan restriction of the determinant. Use one color-weight-zero
# component only. A D-image restricts to zero already on letters.
def determinant():
    def translate(pol,j):
        return apply(pol,lambda t,d,i,a: [(1,((t,d+1,i+j,a),))])
    def pair(A,B):
        out = {}
        for m,v in A.items():
            for n,w in B.items():
                mn,s = canonical(m+n)
                if s:
                    add(out,mn,s*v*w)
        return out
    S = {((0,1,0,0),(0,1,1,0)):1}
    U,V = translate(S,0),translate(S,1)
    R = pair(translate(U,0),translate(V,1))
    for m,x in pair(translate(U,1),translate(V,0)).items():
        add(R,m,-x)
    assert abs(R[((0,1,0,0),(0,1,1,0),(0,3,0,0),(0,3,3,0))])==1
    print('Cartan support size',len(R))


# Direct computation on undivided dot and triple labels. Use a permutation
# sign for triples and an extra sign for crossings between odd arguments.
@cache
def tensors(length,N):
    if length==0:
        return ((),) if N==0 else ()
    ans = []
    for cost in range(1,N-length+2):
        for t in range(2):
            d = cost-2*t
            for i in range(d+1):
                u = (t,d,i)
                for rest in tensors(length-1,N-cost):
                    if not rest or u<=rest[0]:
                        ans.append((u,)+rest)
    return tuple(ans)


def admissible(m):
    return all(x!=y or x[0]==(len(m)==2) for x,y in combinations(m,2))


def operations():
    yield 1,False,lambda t,d,i: [(1,(t,d+1,i))]
    yield 1,False,lambda t,d,i: [(1,(t,d+1,i+1))]
    yield 1,True,lambda t,d,i: [(i,(1,d-1,i-1))] if not t and i else []
    yield 1,True,lambda t,d,i: [(d-i,(1,d-1,i))] if not t and d>i else []
    yield 2,True,lambda t,d,i: [(1,(1,d,i))] if not t else []
    for j in range(4):
        yield 1,True,lambda t,d,i,j=j: [(1,(0,d+3,i+j))] if t else []


def generation():
    for length in (2,3):
        sizes = []
        for N in range(2+length,15):
            rows = {w for w in tensors(length,N) if admissible(w)}
            basis = {}
            for shift,odd,replace in operations():
                for m in tensors(length,N-shift):
                    if not admissible(m):
                        continue
                    col = {}
                    for i,v in enumerate(m):
                        for a,u in replace(*v):
                            word = m[:i]+(u,)+m[i+1:]
                            if not admissible(word):
                                continue
                            s = odd*sum(x[0]==0 for x in m[:i])
                            for x,y in combinations(word,2):
                                if x>y:
                                    s += (length==3)+(x[0]==y[0]==0)
                            dest = tuple(sorted(word))
                            assert dest in rows
                            add(col,dest,(-1)**s*a)
                    eliminate(col,basis)
            assert set(basis)==rows
            sizes.append(len(rows))
        print('Full spans',length,sizes)


if __name__=='__main__':
    print('Joint kernel, ordinary jets, prime',P)
    identities()
    determinant()
    generation()
    ranks()
    print('PASS')
