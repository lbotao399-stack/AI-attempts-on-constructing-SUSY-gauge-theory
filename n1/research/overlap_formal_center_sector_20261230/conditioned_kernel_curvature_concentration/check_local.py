"""Exact finite checks for local.md. No sampling or asymptotic fit."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod
import sympy as s


def resolvent():
    """One charged color block of an actual four-AP adjoint Wilson stencil."""
    i = s.I
    eye, one = s.eye(2), s.eye(64)
    x, y, z = s.Matrix([[0,1],[1,0]]), s.Matrix([[0,-i],[i,0]]), s.diag(1,-1)
    tensor = s.kronecker_product
    gamma = [tensor(x,eye), tensor(y,eye), tensor(z,x), tensor(z,y)]
    chir = tensor(z,z)
    assert all((a*b+b*a == 2*s.eye(4) if j == k else a*b+b*a == s.zeros(4))
               for j,a in enumerate(gamma) for k,b in enumerate(gamma))
    assert all(chir*a == -a*chir for a in gamma)
    grid = list(product(range(2), repeat=4))
    h = 3*one
    hops = []
    for mu in range(4):
        t = s.zeros(16)
        for a,v in enumerate(grid):
            w = list(v)
            w[mu] ^= 1
            t[a,grid.index(tuple(w))] = (-1)**v[mu]
        assert t*t == -s.eye(16)
        hops.append(t)
        h += tensor(t,gamma[mu])
    left = tensor(s.eye(16),chir)
    h = left*h
    assert h == h.H and h*h == 13*one
    # Diagonal fundamental SU(2) with eigenvalue phase a, Ad on E12 has a^2.
    # Perturb the two positive direction-zero edges of one 2-site line.
    changes = []
    for n,b in enumerate((1001,1501)):
        a = s.expand((b+i)**2/(b*b+1))
        assert s.expand(a*a.conjugate()) == 1 and 2-2*s.re(a) < s.Rational(4,1000**2)
        affected = grid.index((n,0,0,0))
        dt = s.zeros(16)
        dt[affected,:] = s.expand(a*a-1)*hops[0][affected,:]
        change = left*(tensor(dt,gamma[0]-s.eye(4))
                       -tensor(dt.H,gamma[0]+s.eye(4)))/2
        changes.append(change.applyfunc(s.expand))
    v0, v1 = changes
    v = v0+v1
    assert v == v.H and h*v != v*h
    e = one[:,[4*j+k for j in (0,8) for k in range(4)]]
    assert e*(e.T*v) == v
    inp = s.Matrix([(a%5)-2+(a%7)*i for a in range(64)])
    for pole in (14,-14):
        gf = (pole*one+h)/(pole*pole-13)
        assert (pole*one-h)*gf == one
        small = (s.eye(8)-e.T*v*gf*e).inv()
        def g(b):
            c = gf*b
            return (c+gf*e*small*(e.T*v*c)).applyfunc(s.expand)
        test = g(inp)
        assert ((pole*one-h-v)*test-inp).applyfunc(s.expand) == s.zeros(64,1)
        f = gf*inp
        main = gf*v0*f + gf*v0*g(v0*f)
        error = g(v1*f)+gf*v1*g(v0*f)
        assert (test-f-main-error).applyfunc(s.expand) == s.zeros(64,1)
        assert error.applyfunc(s.expand) != s.zeros(64,1)
    return 64, 2


def signed_pairs(n):
    grid = list(product(range(n),repeat=4))
    def translate(x,v,ap):
        coords = [a+b for a,b in zip(x,v,strict=True)]
        return tuple(j%n for j in coords), (-1 if ap and sum(j//n for j in coords)%2 else 1)
    f = {x: (x[0]+3*x[2])%7-3 for x in grid}
    h = {x: (x[1]-2*x[3])%11 for x in grid}
    a = {x: (x[0]*x[1]-x[2]+2*x[3])%13-4 for x in grid}
    total = 0
    ell = 1
    while 2*ell <= n:
        low = dict.fromkeys(grid,0)
        for v in product((0,ell),repeat=4):
            lhs, rhs = 0,0
            for x in grid:
                xp,_ = translate(x,v,False)
                xm,sign = translate(x,tuple(-y for y in v),True)
                lhs += f[x]*(a[x]-a[xp])*h[x]
                rhs += ((f[x]-sign*f[xm])*a[x]*h[x]
                        +sign*f[xm]*a[x]*(h[x]-sign*h[xm]))
                low[x] += a[xp]
            assert lhs == rhs
            total += 1
        a = low
        ell *= 2
    return total


def frequency():
    for n in range(-10,5):
        xi = F(2)**n
        scales = [2**k for k in range(20)]
        assert sum(min(F(4),8*ell**2*xi**2)/ell for ell in scales) <= 24*xi
    assert 5**5 == 3125 and 5*F(1,8)*2 > 1
    assert F(5)-4*F(1,4) == 4
    assert all(2*(j-1)+3*(j-1)<5*j for j in range(1,200))


def periods():
    for size in (3,9,27):
        d = s.Matrix(size,size-1,lambda t,j: int(t==j)-int(t==size-1))
        assert s.ones(1,size)*d == s.zeros(1,size-1)
        diff = d[list(range(1,size))+[0],:]-d
        assert (diff.T*diff).det() == size**3


def eighth():
    # General independent centered variable, moments through order 8.
    # Each nonvanishing index occurs at least twice.
    def partitions(n,limit=8):
        if n==0:
            yield ()
        for x in range(2,min(n,limit)+1):
            for p in partitions(n-x,x):
                yield (x,)+p
    def fac(n):
        return prod(range(1,n+1))
    sums = dict.fromkeys(range(1,5),0)
    for partition in partitions(8):
        denom = prod(fac(k) for k in partition)*prod(
            fac(partition.count(k)) for k in set(partition))
        mult = fac(8)//denom
        sums[len(partition)] += mult
    assert list(sums.values()) == [1,119,490,105]
    for n in range(1,8):
        moment = sum(F(2**v.count(-1),3**n)*sum(v)**8
                     for v in product((-1,2),repeat=n))
        assert moment <= 2**8*sum(sums[k]*fac(k)*comb(n,k) for k in sums)
    return sums


if __name__ == "__main__":
    print("L8 charged block (dimension, poles)", resolvent())
    print("L7-L10 AP telescopes", [signed_pairs(n) for n in (4,6)])
    frequency()
    periods()
    print("L11-L15 powers, period Gram, centered eighth counts", eighth())
