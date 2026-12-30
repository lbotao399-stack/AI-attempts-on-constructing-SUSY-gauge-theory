"""Exact checks for Flat.md. Run python3 -I -B flat_checks.py (SymPy).
All interval endpoints use rational directed rounding.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, isqrt, prod


def symbolic():
    import sympy as sp
    t = sp.symbols("t", real=True)
    u = 1 - sp.cos(t)
    f = (1 + (4*u-1)/sp.sqrt(1+12*u**2))/2
    assert sp.series(f, t, 0, 6).removeO() == t**2 + 2*t**4/3
    i = sp.I
    pauli = (sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,-i],[i,0]]), sp.diag(1,-1))
    gamma = [sp.kronecker_product(pauli[0], m) for m in pauli]
    gamma.append(sp.kronecker_product(pauli[1], sp.eye(2)))
    b, r = sp.symbols("b r", real=True)
    x = sp.Symbol("x")
    a = sp.symbols("a:4", real=True)
    K = sum((v*g for v,g in zip(a,gamma)), sp.zeros(4))
    D = (r+b)*sp.eye(4) + i*K  # 2r times the half overlap
    r2 = b*b + sum(v*v for v in a)
    assert (D.H*D-2*r*(r+b)*sp.eye(4)).expand() == (r2-r*r)*sp.eye(4)
    expected = ((x-r-b)**2+sum(v*v for v in a))**2
    assert (D.charpoly(x).as_expr()-expected).expand() == 0
    # Two conjugate charges, each with four complex spin slots.
    s, m = sp.symbols("s m")
    z = s**2 + i*s*sp.sqrt(1-s**2)
    zb = 2*s**2-z
    det_one = ((m+(1-m)*z)*(m+(1-m)*zb))**2
    soft = (s**2 + (1-s**2)*m**2)**2
    assert (det_one**2-soft**2).expand() == 0
    assert soft.subs(s,0) == m**4 and soft.subs(m,0) == s**4

    # Radial Laplacian in four dimensions on functions of x=|y|^2.
    def lap(h):
        return sp.simplify(4*x*sp.diff(h,x,2)+8*sp.diff(h,x))
    assert lap(lap(sp.log(x/4))) == 0
    poly = sp.integrate(x**8*(1-x)**8, x)
    poly /= poly.subs(x,1)
    assert poly.subs(x,0) == 0 and poly.subs(x,1) == 1
    for j in range(1,9):
        assert all(sp.diff(poly,x,j).subs(x,z) == 0 for z in (0,1))
    print("spin norm and characteristic polynomial, two soft quartets,"
          " diagonal expansion, radial cutoff and Laplacian passed")


# Intervals are closed pairs of rationals. Rounding unit is 2^-80.
D = 1 << 80


def radical(x):
    j = isqrt((x.numerator*D*D)//x.denominator)
    return Q(j,D), Q(j+1,D)


@lru_cache(None)
def cosine(k,n):
    """Enclose cos(k*pi/n), n a power of two."""
    k %= 2*n
    if k > n:
        k = 2*n-k
    if k == 0:
        return Q(1), Q(1)
    if k == n:
        return Q(-1), Q(-1)
    if 2*k == n:
        return Q(0), Q(0)
    if 2*k > n:
        lo, hi = cosine(n-k,n)
        return -hi,-lo
    assert n%2 == 0
    lo, hi = cosine(k,n//2)
    return radical((1+lo)/2)[0], radical((1+hi)/2)[1]


def shifted(k,n,t):
    # One step detuning = 2 atan(t), so its sine and cosine are rational.
    co, si = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    l, h = cosine(2*k,n)
    y, z = cosine(n//2-2*k,n)
    return max(Q(-1),l*co-max(si*y,si*z)), min(Q(1),h*co-min(si*y,si*z))


def squared_height(cs):
    u = [(1-hi,1-lo) for lo,hi in cs]
    b = [sum(v[i] for v in u)-1 for i in range(2)]
    e = [radical(1+2*sum(v[i]*w[i] for v,w in combinations(u,2)))[i]
         for i in range(2)]
    g = [(1+x/y)/2 for x in b for y in e]
    return max(Q(0),min(g)),min(Q(1),max(g))


def mesh(n,t=None):
    # One color. Numerators of the product with denominator D^(#labels).
    grid = [cosine(2*k+1,n) if t is None else shifted(k,n,t) for k in range(n)]
    lo, hi, count = 1,1,0
    for labels in combinations_with_replacement(range(n),4):
        if t is not None and labels[-1] == 0:
            continue
        low, upper = squared_height([grid[k] for k in labels])
        assert Q(1,n*n) <= low <= upper <= 1
        mu = 24//prod(factorial(j) for j in Counter(labels).values())
        count += mu
        lo *= int(D*low)**mu
        hi *= (-((-D*upper)//1))**mu
    assert count == n**4-int(t is not None)
    return lo, hi


def enclosure(n,hp,hm,ap):
    # One neutral AP cancels. The two charged grids each omit one factor.
    # Restore exactly the two missing powers of D.
    scale = 10**7
    low, high = [scale*D**2*hp[j]*hm[j] for j in (0,1)]
    l = low//(n**4*ap[1]**2)
    h = -((-high)//(n**4*ap[0]**2))
    assert 0 < l <= h <= l+2
    return l, h


def check(n):
    ap = mesh(n)
    zero = mesh(n,Q(0))
    # 0 < theta = 2N atan(t) < 1/16 on every axis.
    t = Q(1,32*n)
    plus, minus = mesh(n,t),mesh(n,-t)
    assert plus == minus
    soft = squared_height([shifted(0,n,t)]*4)
    assert 0 < soft[0] <= soft[1] < Q(1,100*n*n)
    z = squared_height([shifted(0,n,Q(0))]*4)
    assert z[0] == 0 and z[1] < Q(1,D)
    base = enclosure(n,zero,zero,ap)
    moved = enclosure(n,plus,minus,ap)
    assert base[1] < 2*moved[0] and moved[1] < 2*base[0]
    print(f"N={n}: 10^7 H4/(N^4 p_AP) at zero in {base}, detuned in {moved}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions. Disable -O.")
    symbolic()
    for side in (2,4,8):
        check(side)
