#!/usr/bin/env python3
"""Exact discrete test-moment redistribution for R117; not Wilson dynamics."""
from fractions import Fraction as F
from itertools import product, permutations
from collections import defaultdict
from math import comb

ZERO = F(0)


def add(a, b, scale=F(1)):
    for x, v in b.items():
        a[x] = a.get(x, ZERO) + scale*v
        if not a[x]:
            del a[x]
    return a


def inv(a):
    n = len(a)
    m = [[F(a[i][j]) for j in range(n)] +
         [F(i == j) for j in range(n)] for i in range(n)]
    for j in range(n):
        i = next(i for i in range(j, n) if m[i][j])
        m[i], m[j] = m[j], m[i]
        s = m[j][j]
        m[j] = [x/s for x in m[j]]
        for i in range(n):
            if i != j:
                s = m[i][j]
                m[i] = [x-s*y for x, y in zip(m[i], m[j])]
    return [row[n:] for row in m]


def dual(d, points):
    h = [[sum(F(x)**(i+j) for x in points)
          for j in range(d+1)] for i in range(d+1)]
    hi = inv(h)
    eta = [{x: sum(hi[j][r]*x**j for j in range(d+1))
            for x in points} for r in range(d+1)]
    for r in range(d+1):
        for q in range(d+1):
            assert sum(v*x**q for x, v in eta[r].items()) == (q == r)
    return eta


def split_axis(f, j, eta):
    """Return Q first, then each P_r. Coefficients use actual discrete sum."""
    mm = {}
    d = len(eta)
    for x, v in f.items():
        key = x[:j] + x[j+1:]
        u = mm.setdefault(key, [ZERO]*d)
        for r in range(d):
            u[r] += v*x[j]**r
    p = [dict() for _ in eta]
    for key, u in mm.items():
        for r, et in enumerate(eta):
            if u[r]:
                for y, ev in et.items():
                    v = u[r]*ev
                    if v:
                        p[r][key[:j]+(y,)+key[j:]] = v
    q = dict(f)
    for x in p:
        add(q, x, F(-1))
    return [q]+p


def monomial(x, a):
    v = 1
    for t, q in zip(x, a):
        v *= t**q
    return v


def initial(f):
    v = [dict() for _ in range(4)]
    for x, value in f.items():
        mx = max(abs(t) for t in x)
        js = [j for j, t in enumerate(x) if abs(t)==mx]
        assert mx
        for j in js:
            v[j][x] = value/len(js)
    return v


def balanced(f, d, points):
    eta = dual(d, points)
    v = initial(f)
    w = [dict() for _ in range(4)]
    leak = dict()
    routes = [0, 0, 0, 0]

    def descend(a, i, j, labels):
        if not a:
            return
        if j < 4:
            for k, b in enumerate(split_axis(a, j, eta)):
                descend(b, i, j+1, labels+(k-1,))
            return
        qs = [k for k, t in enumerate(labels) if t == -1]
        if any(q != i for q in qs):
            dst = i
            routes[0] += 1
        elif qs:
            dst = (i+1)%4
            assert labels[dst] >= 0
            routes[1] += 1
        else:
            choices = [k for k in range(4) if sum(labels)-labels[k] > d]
            if not choices:
                add(leak, a)
                routes[3] += 1
                return
            dst = choices[0]
            routes[2] += 1
        assert all(x[dst] != 0 for x in a)
        add(w[dst], a)

    for i in range(4):
        descend(v[i], i, 0, ())
    ret = dict(leak)
    for a in w:
        add(ret, a)
    assert ret == f
    # Independently check all per-clock cubic polynomial moments.
    qs = [a for a in product(range(d+1), repeat=3) if sum(a)<=d]
    moments = 0
    for i, a in enumerate(w):
        for alpha in qs:
            m = defaultdict(F)
            for x, value in a.items():
                z = x[:i]+x[i+1:]
                m[x[i]] += value*monomial(z, alpha)
            assert all(value == 0 for value in m.values())
            moments += len(m)
    # Leak coefficient evaluated directly from full original chart.
    expected = dict()
    exc = 0
    for alpha in product(range(d+1), repeat=4):
        if all(sum(alpha)-alpha[j]<=d for j in range(4)):
            coeff = sum(v*monomial(x,alpha) for x,v in f.items())
            if d==3:
                assert sum(alpha)<=3 or alpha==(1,1,1,1)
            if d==2:
                assert sum(alpha)<=2
            if coeff:
                for x in product(points, repeat=4):
                    value = coeff
                    for j in range(4):
                        value *= eta[alpha[j]][x[j]]
                    if value:
                        add(expected, {x:value})
            exc += 1
    assert expected == leak
    return v,w,leak,routes,moments,exc


def shell_fixture():
    f = {}
    for i in range(4):
        for s in (-2,2):
            x = tuple(s if j==i else 0 for j in range(4))
            f[x] = F(1)
    for x in product((-1,1), repeat=4):
        f[x] = F(-1,2)
    assert all(sum(x*x for x in row)==4 for row in f)
    return f


def perm_parity(p):
    return (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))


def proper_only_fixture():
    # Proper orbit and reflected orbit of distinct absolute coordinates.
    # The signed function is proper invariant but NOT singly reflection-even.
    f = {}
    for p in permutations(range(4)):
        for signs in product((-1,1), repeat=4):
            x = tuple(signs[i]*(p[i]+1) for i in range(4))
            orientation = F(perm_parity(p)*signs[0]*signs[1]*signs[2]*signs[3])
            f[x] = orientation
    assert any(f[x]!=f[(-x[0],)+x[1:]] for x in f)
    for x, v in f.items():
        y=(x[1],-x[0],x[2],x[3])
        assert f[y]==v
    assert sum(v*monomial(x,(1,1,1,1)) for x,v in f.items())==0
    return f


def thermal_checks(v,w,Ns=(18,32)):
    count=nonzero=0
    for N in Ns:
        for q in (F(1),F(1,3),F(15,16),F(2,3)):
            for i in range(4):
                def weight(t):
                    assert 0<abs(t)<=N//2
                    return q**abs(t) + (q**(N-abs(t)) if q!=1 else 0)
                before = sum(m*weight(x[i]) for x,m in v[i].items())
                after = sum(m*weight(x[i]) for x,m in w[i].items())
                assert after == 0
                nonzero += (before!=0)
                count += 1
    return count,nonzero


def power_checks():
    checks=0
    for a,b,K,N,B in product((F(1,8),F(1,49)), (F(5),F(17)),
                              (F(1,50),F(1,3)), (18,100), (F(1),F(5,3))):
        for d in (2,3):
            v = a**-2*(a*b)**4*b**3*(b*K)**(d+1)*b*(N*K)**3*B/(b*N**3)
            assert v == B*a**2*b**(8+d)*K**(4+d)
            checks += 1
        # Remove grid zero in a three-dimensional cube, counting in units
        # of a fundamental grid spacing (the geometric 2pi goes in C).
        L = int(N*K)
        n = (2*L+1)**3-1
        if N*K<1:
            assert n==0
        else:
            assert n <= 27*(N*K)**3
        checks += 1
    return checks


def ward_periodic():
    # Exact N=8 torus, with R=1 numerical fixture. Choose sine nodes
    # u*=pi/2 and k=(pi/2,pi/2,pi/2,0). This exercises the precise
    # periodic derivative of the cutoff times sine-subtracted test,
    # not a claim about physical soft scaling.
    N=8
    coords=range(-N//2,N//2)
    def wrap(t):
        return (t+N//2)%N-N//2
    def sine(t):
        return (0,1,0,-1)[t%4]
    def Ftest(x):
        r=max(map(abs,x))
        rho=sine(x[0]+x[1]+x[2])-sum(sine(t) for t in x[:3])
        return F(rho) if r>1 else ZERO
    def shifted(x,j,sgn):
        return x[:j]+(wrap(x[j]+sgn),)+x[j+1:]
    totals=[0,0,0,0]
    moments=exc=nt=nz=0
    seam=0
    for mu in range(4):
        f={}
        for x in product(coords,repeat=4):
            val=(Ftest(shifted(x,mu,1))-Ftest(shifted(x,mu,-1)))*F(3,7)/2
            # At r=0 the entire near cutoff has vanished.
            assert val==0 or max(map(abs,x))>=1
            if val:
                f[x]=val
                seam+=any(t==-N//2 for t in x)
        if not f: continue
        assert sum(f.values())==0
        v,w,leak,routes,m,e=balanced(f,0,(-1,1))
        assert not leak
        lhs=sum(sum(abs(val) for val in g.values()) for g in w)
        assert lhs<=81*sum(abs(val) for val in f.values())
        # Each chart support is separated on this same *even* torus.
        for i,g in enumerate(w):
            assert all(0<abs(x[i])<=N//2 for x in g)
        c,n=thermal_checks(v,w,(N,))
        nt+=c; nz+=n; moments+=m; exc+=e
        totals=[a+b for a,b in zip(totals,routes)]
    assert seam>0 and nt>0
    print("PASS periodic Ward:", totals, "degree-zero tensor terms;", moments,
          "clock marginals;", exc, "exact leakage cancellations;", nt,
          "two-arc checks;", nz, "nonzero initial sums;", seam, "nonzero seam-site coefficients.")


def main():
    route_totals=[0,0,0,0]
    moment_checks=exceptional=zero_checks=nonzero=0
    d3=3
    # A discrete spherical-mean-zero test and independent proper-only test.
    for f,d in ((shell_fixture(),3), (shell_fixture(),2), (proper_only_fixture(),3)):
        points=(-2,-1,1,2)
        v,w,leak,routes,mom,exc=balanced(f,d,points)
        assert not leak
        ct,nz=thermal_checks(v,w)
        zero_checks+=ct; nonzero+=nz
        route_totals=[a+b for a,b in zip(route_totals,routes)]
        moment_checks+=mom; exceptional+=exc
    # Finite cubature nuisance: perturb the exact shell at one point; the
    # nonzero tensor leakage is explicitly reconstructed, never set to zero.
    f=shell_fixture()
    f[(4,1,1,1)] = F(1,97)
    v,w,leak,routes,mom,exc=balanced(f,d3,(-2,-1,1,2))
    assert leak
    ct,nz=thermal_checks(v,w)
    zero_checks+=ct; nonzero+=nz
    route_totals=[a+b for a,b in zip(route_totals,routes)]
    moment_checks+=mom; exceptional+=exc
    assert nonzero>0 and route_totals[1]>0
    # Quartic anisotropic witness: no all-chart fourth-order moment annihilation
    # by the same argument (alpha=(4,0,0,0) is exceptional at d=4).
    f=shell_fixture()
    alpha=(4,0,0,0)
    assert all(sum(alpha)-alpha[j]<=4 for j in range(4))
    assert sum(v*monomial(x,alpha) for x,v in f.items()) == 24
    checks=power_checks()
    ward_periodic()
    print("PASS:",route_totals,"exact tensor routing terms (retained, sole-Q reassigned, pure-P reassigned, leakage)",
          moment_checks,"per-clock transverse moments;",exceptional,"exceptional multiindices;",
          zero_checks,"all-gap rational clock checks;",nonzero,"nonzero pre-routing sums;",
          checks,"physical price/grid-count checks; proper-only and degree-four veto controls.")

if __name__=="__main__":
    main()
