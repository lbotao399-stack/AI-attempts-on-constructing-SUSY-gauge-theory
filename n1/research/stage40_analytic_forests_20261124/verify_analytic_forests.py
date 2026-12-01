#!/usr/bin/env python3
"""Exact finite Gaussian heat-identity and normalized-path pole fixtures."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial
import json


def exponents(d, limit):
    if d == 0:
        yield ()
        return
    for n in range(limit+1):
        for tail in exponents(d-1, limit-n):
            yield (n,) + tail


def poly_add(out, key, value):
    out[key] = out.get(key, F(0)) + value
    if not out[key]:
        del out[key]


def gaussian_wick_polynomial(alpha, covariances):
    """Wick polynomial for C + t R + s D, independently of heat expansion."""
    d = len(alpha)
    @lru_cache(None)
    def rec(a):
        if not any(a):
            return {(0,0): F(1)}
        if sum(a) % 2:
            return {}
        i = next(j for j,v in enumerate(a) if v)
        b = list(a)
        b[i] -= 1
        out = {}
        for j,n in enumerate(b):
            if not n:
                continue
            c = b.copy()
            c[j] -= 1
            for (k,l), v in rec(tuple(c)).items():
                for k1,l1,matrix in ((0,0,covariances[0]), (1,0,covariances[1]), (0,1,covariances[2])):
                    poly_add(out,(k+k1,l+l1),n*v*matrix[i][j])
        return out
    return rec(tuple(alpha))


def heat(polynomial, matrix):
    """Apply one normalized covariance derivative: (1/2) sum R_ij d_i d_j."""
    out = {}
    for a, coefficient in polynomial.items():
        for i, j in product(range(len(a)), repeat=2):
            if not a[i] or not a[j]-(i == j):
                continue
            b = list(a)
            b[i] -= 1
            b[j] -= 1
            poly_add(out,tuple(b),coefficient*matrix[i][j]*a[i]*(a[j]-(i==j))/2)
    return out


def heat_identity(alpha, covariances):
    @lru_cache(None)
    def core(a):
        return gaussian_wick_polynomial(a,(covariances[0],zero,zero)).get((0,0),F(0))
    zero = tuple(tuple(F(0) for _ in alpha) for _ in alpha)
    result = {}
    tpoly = {alpha:F(1)}
    for k in range(sum(alpha)//2+1):
        spoly = tpoly
        for l in range(sum(alpha)//2-k+1):
            value = sum((v*core(a) for a,v in spoly.items()),F(0))/factorial(k)/factorial(l)
            if value:
                result[k,l] = value
            spoly = heat(spoly,covariances[2])
        tpoly = heat(tpoly,covariances[1])
    return result


def quaternion_mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    # Quaternion convention a0 I + i sum ak sigma_k (minus cross product).
    return (w*W-x*X-y*Y-z*Z,
            w*X+x*W-y*Z+z*Y,
            w*Y+y*W-z*X+x*Z,
            w*Z+z*W-x*Y+y*X)


def qscale(q,t):
    return tuple(t*x for x in q)


def qsum(qs):
    qs=list(qs)
    return tuple(sum((q[i] for q in qs),F(0)) for i in range(4))


def unit(q):
    return sum(x*x for x in q)==1


def verify_paths():
    one=(F(1),F(0),F(0),F(0)); A=(F(0),F(1),F(0),F(0)); third=(F(0),F(0),F(0),F(1))
    plus=(F(-1,2),F(1,2),F(1,2),F(1,2)); minus=(F(-1,2),F(-1,2),F(-1,2),F(-1,2))
    offsets=list(product(range(3),repeat=3))
    special_a=(1,0,0); special_b=(2,0,0)
    remaining=[r for r in offsets if r not in (special_a,special_b)]
    residual={special_a:one,special_b:qscale(one,-1)}
    for j,r in enumerate(remaining[:22]):
        residual[r]=qscale(one,(-1)**j)
    for r,q in zip(remaining[22:],(one,plus,minus)):
        residual[r]=q
    assert all(unit(q) for q in residual.values())
    assert qsum(residual[r] for r in remaining)==(0,0,0,0)
    # Two coarse cells along direction 0, one in each transverse direction.
    # Increasing-coordinate forest contains internal direction-0 edges only
    # at transverse offset (0,0,0). All other direction-0 links are free.
    def link(pos,mu,U):
        if mu!=0:
            return one
        t=pos[0]; trans=tuple(pos[1:]); r=t%3
        if r==2 and t//3==0:
            return quaternion_mul(U,residual[trans])
        if t==0 and trans==special_a:
            return A
        if t==4 and trans==special_b:
            return A
        return one
    def step(pos,mu):
        sizes=(6,3,3,3)
        return tuple((p+(i==mu))%sizes[i] for i,p in enumerate(pos))
    def forest(root,offset,U):
        pos=root; word=one
        for mu,n in enumerate(offset):
            for _ in range(n):
                word=quaternion_mul(word,link(pos,mu,U))
                pos=step(pos,mu)
        assert word==one
        return pos
    checks=0
    moments=[]
    for U,expected in ((one,(0,0,0,0)),(third,(0,0,2,0))):
        values=[]
        for offset in product(range(3),repeat=4):
            pos=forest((0,0,0,0),offset,U)
            word=one; crossed=0
            for _ in range(3):
                crossed+=pos[0]==2
                word=quaternion_mul(word,link(pos,0,U)); pos=step(pos,0)
            assert pos==forest((3,0,0,0),offset,U)
            assert crossed==1
            assert unit(word)
            values.append(word); checks+=1
        total=qsum(values)
        assert total==expected, (U,total,expected)
        moments.append([str(x/81) for x in total])
    # Z(4i) <= sum_{n=0}^4 (-4)^n/(n!(n+1)!) = -1/45.
    partial=sum((F((-4)**n,factorial(n)*factorial(n+1)) for n in range(5)),F(0))
    assert partial==F(-1,45)
    for n in range(4,128):
        assert F(4,(n+1)*(n+2))<1
    return {'path_products_checked':checks,'M_on_I_and_i_sigma3':moments,'Z_4i_upper_bound':str(partial)}


def main():
    counts={}
    for d,limit in ((2,10),(3,8),(4,6)):
        C=tuple(tuple(F(3+i,2) if i==j else F(1,7+abs(i-j)) for j in range(d)) for i in range(d))
        R=tuple(tuple(F((-1)**(i+j),17+i+j) for j in range(d)) for i in range(d))
        D=tuple(tuple(F(i+j+1,101+abs(i-j)) for j in range(d)) for i in range(d))
        n=0; coeffs=0
        for alpha in exponents(d,limit):
            actual=heat_identity(alpha,(C,R,D))
            expected=gaussian_wick_polynomial(alpha,(C,R,D))
            assert actual==expected,(d,alpha,actual,expected)
            n+=1; coeffs+=(sum(alpha)//2+1)*(sum(alpha)//2+2)//2
        counts[str(d)]={'monomials':n,'all_possible_bivariate_coefficients':coeffs}
    # Check (14) squared, using pi <= 4 for the odd-moment lower bound.
    # E|Z|^(2k)=(2k)!/(2^k k!), E|Z|^(2k+1)^2=2^(2k+1)(k!)^2/pi.
    for n in range(129):
        k=n//2
        lower=F(factorial(n),2**k*factorial(k))**2 if not n%2 else F(2**(2*k+1)*factorial(k)**2,4)
        assert factorial(n)<=4**n*lower
    return {'heat_identity':counts,'absolute_moment_factorial_inequalities':129,'pole_fixture':verify_paths()}

if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
