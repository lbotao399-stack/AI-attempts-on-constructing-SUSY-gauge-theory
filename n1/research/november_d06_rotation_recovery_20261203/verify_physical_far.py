#!/usr/bin/env python3
"""Exact finite projection/clock/physical scaling/Fekete tests. No gauge-law tests."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import sympy as S


def check_modes():
    # Root-of-unity phase identities are tested in a cyclotomic quotient;
    # no floating phase rounding. Matrix elements of arbitrary local insertions.
    x = S.symbols('x')
    tests = 0
    for n in (2, 3, 4, 5, 6, 7):
        cyclo = S.cyclotomic_poly(n, x)
        sums = [S.rem(sum(x**((d*j)%n) for j in range(n)), cyclo, x) for d in range(n)]
        for d in product(range(n), repeat=3):
            expected = n**3 if d == (0,0,0) else 0
            site = 7+3*x
            numerator = S.rem(S.prod(sums[q] for q in d)*site, cyclo, x)
            assert S.rem(numerator-expected*site, cyclo, x)==0
            tests += 1
    return tests


def check_clock():
    # Positive transfer finite spectral atoms, including a tied transition h=0,
    # one strict reverse atom, and noninteger positive window weights.
    b = 7
    ts = tuple(range(b+1, 2*b))
    w = {t:F((t-b)*(2*b-t), b*b) for t in ts}
    pairs = [(F(1),F(5,7)), (F(13,14),F(1,2)), (F(6,7),F(3,5)),
             (F(3,7),F(2,9)), (F(1,71),F(6,37))]
    # r=e^-h. Use a rational threshold r>=6/7 to check finite window.
    bin_mass = sum(m for r,m in pairs if r >= F(6,7))
    wl = sum(w.values())
    l = F(6,7)**(2*b)
    total = sum(w[t]*sum(m*r**t for r,m in pairs) for t in ts)
    assert total >= wl*l*bin_mass > 0
    assert total >= wl*sum(m*r**(2*b) for r,m in pairs)
    # Extra backward thermal weights never reduce the bound.
    n = 4*b
    total_back = sum(w[t]*sum(m*r**(n-t) for r,m in pairs if r < 1) for t in ts)
    assert total + total_back >= total
    return len(ts)*len(pairs)


def check_fekete():
    # Exact finite grid max-Vandermonde cardinal bound and the resulting
    # tensor operator norm. Nodes chosen on the grid only.
    grids = [tuple(map(F, (1,2,3,4,5,6))), tuple(F(i,7) for i in range(1,10))]
    counts = 0
    for grid in grids:
        for n in range(1, min(5,len(grid))+1):
            def vand(xs):
                return S.prod(b-a for a,b in combinations(xs,2))
            nodes = max(combinations(grid,n), key=lambda xs:abs(vand(xs)))
            det = vand(nodes)
            assert det!=0
            for x in grid:
                cards = [
                    S.prod((x-other)/(node-other) for other in nodes if other!=node)
                    for node in nodes
                ]
                for j,c in enumerate(cards):
                    replacement = list(nodes)
                    replacement[j] = x
                    assert vand(replacement)==c*det and abs(c)<=1
                    counts += 1
                assert sum(map(abs,cards))<=n
                for k in range(n):
                    assert sum(c*t**k for c,t in zip(cards,nodes))==x**k
    # Tensor coefficient product norm equals product of L1 norms.
    c = [[F(1,2),-F(1,3),F(5,6)],[F(2,3),F(1,3)],
         [F(1,5),-F(4,5),F(9,10)], [F(1)]]
    lhs = sum(abs(S.prod(cs)) for cs in product(*c))
    rhs = S.prod(sum(map(abs,cs)) for cs in c)
    assert lhs==rhs and lhs<=S.prod(map(len,c))
    return counts


def check_scaling_and_moments():
    # Physical a^-2 resolution, quartic test, 4d shell sum and one soft clock.
    # On the max b~a^-1, b^-7/3 a^(-2/3+eps)=a^(5/3+eps).
    a,b,k,L,u = S.symbols('a b k L u',positive=True)
    lhs=a**(-2)*(a*b)**4*b**4*(L/b)*k**3
    assert S.simplify(lhs-L*a**2*b**7*k**3)==0
    ep=S.symbols('eps',positive=True)
    ks=a**(-S.Rational(2,3)+ep)*b**(-S.Rational(7,3))
    assert S.simplify(lhs.subs(k,ks)-L*a**(3*ep))==0
    assert S.simplify(ks.subs(b,1/a)-a**(S.Rational(5,3)+ep))==0
    # Fixed P cannot replace floors by smaller powers of a. Joint calendar
    # N^-1=36 a²; errors in (g+N^-1)(k+N^-1)^3 use a⁴ instead of a^6.
    for j in range(1,5):
        a_=F(1,36*3**j)
        N=36*3**(2*j)
        P=3**j
        assert F(1,N)==36*a_**2
        assert a_*N==P
        assert (1/a_**2)/(P**3)==36**3*a_
    r,x,s,v=S.symbols('r x s v',positive=True)
    assert S.expand(sum((-1)**j*comb(6,j)*r*x**j for j in range(7))-r*(1-x)**6)==0
    join=3/(16*S.pi**2)*(s**2-(s*v)**2)*4*S.pi*(s*v)**2*s/(2*S.pi)**3
    vel=S.Rational(15,2)*v*v*(1-v*v)
    assert S.simplify(join-s**5*vel/(80*S.pi**4))==0
    assert S.integrate(vel,(v,0,1))==1
    assert S.integrate(v*v*vel,(v,0,1))==F(3,7)
    assert F(11,60)/80==F(11,4800)
    # Laplace inverse sixth constant (1/5!) times the Gamma(6) integral.
    t,h=S.symbols('t h',positive=True)
    assert S.simplify(S.integrate(t**5*S.exp(-(h+a)*t),(t,0,S.oo))/S.factorial(5)-(h+a)**(-6))==0


if __name__=='__main__':
    print('PASS exact cyclic 3d projection sector counts:',check_modes())
    print('PASS exact positive weighted clock contributions:',check_clock())
    print('PASS finite Fekete replacement/cardinal tests:',check_fekete())
    check_scaling_and_moments()
    print('PASS exact physical shell price/calendar floors/sixth difference/velocity law.')
