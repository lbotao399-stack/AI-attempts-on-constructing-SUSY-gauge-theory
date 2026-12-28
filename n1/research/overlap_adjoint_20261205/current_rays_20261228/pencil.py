"""Exact rank tests for the two derivative choices at the first possible order.

The coefficient generator differentiates two copies separately. It does not
use the bidiagonal pairing or the formula for the missing linear form.
Only the two relevant layers of a filled wedge need to be multiplied.
"""
from itertools import combinations
from math import comb, factorial, gcd

assert __debug__


def layer(n):
    return [(i, n-i) for i in range(n+1)]


def derivative(index):
    """Coefficient of partial_1 x partial_2 x in the scalar exterior algebra."""
    a, b = index
    terms = {}
    for i in range(a+1):
        for k in range(b+1):
            u, v = (i+1, k), (a-i, b-k+1)
            if u == v:
                continue
            w = (i+1)*(b-k+1)
            if (sum(u), u) > (sum(v), v):
                u, v = v, u
                w = -w
            terms[u,v] = terms.get((u,v),0)+w
    return {p:x for p,x in terms.items() if x}


def matrix(d, i):
    # Rows: the degree d-1 holes. Columns: the degree d output.
    # Pairings within one layer or outside this range cannot contribute.
    mat = [[] for _ in range(d)]
    for (u, v), a in derivative((d-2+i, d-1-i)).items():
        if sum(u)==d-1 and sum(v)==d:
            mat[u[0]].append((v[0], a))
    return mat


def primitive(x):
    g = gcd(*x.values())
    return {i:z//g for i,z in x.items()} if g>1 else x


def append(basis, column):
    # Integer column operations with nonzero rescalings.
    x = column.copy()
    while x:
        i = max(x)
        if i not in basis:
            basis[i] = primitive(x)
            return
        b = basis[i]
        r, s = b[i], x[i]
        g = gcd(r,s)
        r //= g
        s //= g
        y = {k:v*r for k,v in x.items()}
        for k,v in b.items():
            z = y.get(k,0)-s*v
            if z:
                y[k] = z
            else:
                y.pop(k,None)
        x = primitive(y)


def minors(rows, which):
    # Wedge the given rows, marking the number from the second matrix.
    t = {(0,0):1}
    for v in which:
        new = {}
        for (ex,mask),value in t.items():
            for sw,mat in enumerate(rows):
                for col,z in mat[v]:
                    if mask >> col & 1:
                        continue
                    sign = -1 if (mask >> col).bit_count()%2 else 1
                    key = ex+sw, mask | (1 << col)
                    new[key] = new.get(key,0)+sign*value*z
        t = {j:p for j,p in new.items() if p}
    return t


def expected(d,s,k):
    return comb(d+1,s)-(comb(d+1-k,s-k) if k<=s else 0)


def probe(d,s,rows):
    all_terms=[]
    for hole in combinations(range(d),s):
        all_terms.append(minors(rows,hole))
    span={}
    points=[(0,1),(1,0),(1,-1),(1,2),(3,1),(-2,3),(2,1),(7,-4),(1,5)]
    assert s+1<=len(points)
    for k,(a,b) in enumerate(points[:s+1],1):
        for coeff in all_terms:
            vec={}
            for (j,m),v in coeff.items():
                vec[m]=vec.get(m,0)+factorial(s)*a**(s-j)*b**j*v
            append(span,{m:w for m,w in vec.items() if w})
        assert len(span)==expected(d,s,k),(d,s,k,len(span))
    return len(span)


def triangular(d,s,rows):
    # Gap of the target. Each hole v allows the two outputs d-1-v and d-v.
    count=off=0
    for target in combinations(range(d+1),s):
        gap=next(w for w in range(d+1) if w not in target)
        lo=sum(x<gap for x in target)
        holes=tuple(d-1-a+int(a>gap) for a in target)
        coeff=minors(rows,holes)
        key=sum(1<<i for i in target)
        p=1
        for a,v in zip(target,holes):
            p *= v*d-a*(d-1)
        assert p and coeff[s-lo,key]==p
        weight=sum(i*i for i in target)
        for (degree,mask),a in coeff.items():
            if degree!=s-lo or mask==key:
                continue
            u=[i for i in range(d+1) if mask>>i & 1]
            assert a and len(u)==s and sum(u)==sum(target)
            assert sum(i*i for i in u)<weight
            off+=1
        count+=1
    return count,off


def run():
    ranks=total=smaller=0
    for d in range(2,13):
        rows=[matrix(d,i) for i in range(2)]
        p=derivative((0,2*d-2))
        assert p[(0,d),(1,d-1)]==-d
        piv=less=0
        for s in range(1,d+1):
            n,z=triangular(d,s,rows)
            assert n==comb(d+1,s)
            piv+=n
            less+=z
            if d<=8:
                assert probe(d,s,rows)==n
                ranks+=s+1
        assert piv==2**(d+1)-2
        print('layer',d,'diagonal',piv,'strictly smaller',less)
        total+=piv
        smaller+=less
    assert derivative((0,0))=={((0,1),(1,0)):-1}
    assert smaller>0
    print('rational ranks',ranks,'pivots',total,'off diagonal',smaller)
    # A vanishing link at the end destroys generation even in exterior degree one.
    rows=[matrix(5,i) for i in range(2)]
    assert rows[1][0][0][0]==5
    rows[1][0]=[]
    span={}
    for mat in rows:
        for v in mat:
            append(span,dict(v))
    assert len(span)==5
    print('broken endpoint control',len(span),'of',6)
    print('PASS')


if __name__=='__main__':
    run()
