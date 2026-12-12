#!/usr/bin/env python3
"""Exact rational filter, finite locality, rank and centered cutoff replay."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def cheb(m, z):
    a, b = Q(1), z
    for _ in range(1, m):
        a, b = b, 2*z*b-a
    return a if m == 0 else b


def coeff_filter(m, y, k):
    """Cheb polynomial composition at affine y-k*x; increasing degrees."""
    a, b = [Q(1)], [y, -k]
    for _ in range(1, m):
        z = [Q(0)]*(len(b)+1)
        for j, v in enumerate(b):
            z[j] += 2*y*v
            z[j+1] -= 2*k*v
        for j, v in enumerate(a):
            z[j] -= v
        a, b = b, z
    return [v/b[0] for v in b]


checks = 0
for L, u, m in product((Q(2), Q(3), Q(5, 2)), (Q(1, 8), Q(1, 3), Q(3, 4)), range(1, 10)):
    y, k = (L*L+u*u)/(L*L-u*u), 2/(L*L-u*u)
    den = cheb(m,y)
    assert den == (((L+u)/(L-u))**m+((L-u)/(L+u))**m)/2
    polynomial = coeff_filter(m,y,k)
    assert polynomial[0] == 1 and len(polynomial) == m+1
    for j in range(41):
        s = L*j/40
        p = cheb(m,y-k*s*s)/den
        assert p == sum(v*s**(2*i) for i,v in enumerate(polynomial))
        if s >= u:
            assert abs(p) <= 1/den
        elif s:
            h = (1-p)/s
            assert 0 <= p <= 1 and h*h <= m/(L*u)
        checks += 1


def mul(a, b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def add(a, b):
    return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]


def scale(t, a):
    return [[t*x for x in row] for row in a]


def trans(a):
    return list(map(list,zip(*a)))


ranges = 0
for n, m, seam in product((9, 11, 12), range(1, 5), (-1, 1)):
    A = [[Q(0)]*n for _ in range(n)]
    for i in range(n):
        j=(i+1)%n
        A[i][j] = Q(i+1,30)*(seam if j == 0 else 1)
        A[j][i] = -A[i][j]
    astar = trans(A)
    x = mul(A,astar)
    I = [[Q(i==j) for j in range(n)] for i in range(n)]
    poly = coeff_filter(m,Q(65,63),Q(128,63))
    B = [[Q(0)]*n for _ in range(n)]
    power = I
    for b in poly[1:]:
        B = add(B,scale(-b,power))
        power = mul(power,x)
    H = mul(astar,B)
    assert scale(-1,H) == trans(H)
    for i,j in product(range(n),repeat=2):
        if min((i-j)%n,(j-i)%n)>2*m-1:
            assert H[i][j] == 0
            ranges+=1


def mul_sqfree(f, g):
    """Exterior polynomial in full pairs (even pair variables commute)."""
    out = {}
    for i, a in f.items():
        for j, b in g.items():
            if not i&j:
                out[i|j] = out.get(i|j, Q(0)) + a*b
    return {i:x for i,x in out.items() if x}


clips = rank = singulars = bad = 0
for signed in product(range(-3,4), repeat=3):
    P=prod(signed)
    ss=sorted(map(abs,signed))
    for u in (Q(1,2),Q(3,2),Q(2),Q(3)):
        clipped = prod(max(s,u) for s in ss)
        assert clipped == max(u**j * prod(ss[j:]) for j in range(4))
        clips+=1
        if P <= 0 or ss[0]<u/2:
            assert clipped<=2*(clipped-P)
            bad+=1
        full, change, soft = {0:Q(1)}, {0:Q(1)}, {0:Q(1)}
        r = sum(x<u for x in ss)
        for j,t in enumerate(signed):
            x = Q(t*t)
            cut = x < u*u
            p = (u*u/(u*u+x))**4 if cut else Q(0)
            b = (1-p)/t if t else Q(0)
            full = mul_sqfree(full,{0:t,1<<j:Q(1)})
            change = mul_sqfree(change,{0:Q(1),1<<j:-b})
            soft = mul_sqfree(soft,{0:t,1<<j:p})
        assert mul_sqfree(change,full) == soft
        assert all(i.bit_count()<=r for i in soft)
        required = sum(1<<j for j,t in enumerate(signed) if not t)
        if required:
            assert all(i&required==required for i in soft)
            singulars+=1
        rank+=1

moments = 0
for w in product(range(-3,4), repeat=4):
    raw, ab = sum(w),sum(map(abs,w))
    if raw <= 0:
        continue
    f,g=(Q(1),Q(3,2),Q(-5),Q(0)),(Q(9,7),Q(2),Q(5),Q(-1))
    sign=tuple((x>0)-(x<0) for x in w)

    def avg(p,*words):
        return sum(Q(x,sum(p))*prod(y[i] for y in words) for i,x in enumerate(p))

    def cov(p,f,g):
        return avg(p,f,g)-avg(p,f)*avg(p,g)

    def centered(p,f,g,n):
        F,G,N = avg(p,f),avg(p,g),avg(p,n)
        return avg(p,f,g,n)-F*avg(p,g,n)-G*avg(p,f,n)-N*avg(p,f,g)+2*F*G*N

    absw=tuple(map(abs,w))
    mean=Q(raw,ab)
    assert cov(w,f,g)-cov(absw,f,g)==centered(absw,f,g,sign)/mean - cov(absw,f,sign)*cov(absw,g,sign)/mean**2
    for v in (Q(1,4),Q(3,2),Q(7,2)):
        n=tuple(Q(abs(x)<v) for x in w)
        mw=tuple(max(abs(x),v) for x in w)

        def dvd(*words):
            return avg(mw,*words,n)-avg(mw,*words)*avg(mw,n)

        assert dvd(f,g)-dvd(f)*avg(mw,g)-avg(mw,f)*dvd(g)==centered(mw,f,g,n)
        moments+=1

print(f"{checks} exact filter samples, {ranges} strict zero kernel entries")
print(f"{clips} max cofactor clips, {bad} canonical exceptional cases, {rank} soft rank identities, {singulars} exact zero cases")
print(f"{moments} exact connected sign/flow moment cases")
