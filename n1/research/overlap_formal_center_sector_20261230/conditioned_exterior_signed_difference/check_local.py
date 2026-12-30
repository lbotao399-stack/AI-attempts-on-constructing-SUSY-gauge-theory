"""Finite rational checks of exterior charge arguments, without continuum estimates."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

eps, cap, kappa = F(1, 120), F(21, 2500), F(1, 10**7)
err = F(1, 10**5)
assert eps + 3*err < cap and 6*cap < 2
assert (4*eps+6*err)**2 < 4*(1-60*cap)
assert eps**2 + 2*kappa/(1-eps**2/2) < cap**2
assert 15*3728+1 < 256**2
assert 6*cap**2*(12*3728+4) < 2*F(314159, 100000)**2/(1+5*cap)
assert 6*cap**2*(12*3729+4) > 2*F(314160, 100000)**2/(1+5*cap)


def incidence(n):
    axes = range(4)
    sites = list(product(range(n), repeat=4))
    edges = list(product(sites, axes))

    def shift(x, i):
        return tuple((z+(k == i)) % n for k, z in enumerate(x))

    faces = [(x, i, j, ((x,i), (shift(x,i),j), (shift(x,j),i), (x,j)))
             for x in sites for i, j in combinations(axes, 2)]
    adj = {e: set() for e in edges}
    for *_, square in faces:
        for e in square:
            adj[e].update(set(square)-{e})
    assert {len(a) for a in adj.values()} == {18}
    cubes = [[(tuple((z+b) % n for z,b in zip(x, offset, strict=True)), i)
              for i in axes for offset in product((0,1), repeat=4) if not offset[i]]
             for x in sites]
    for mu in axes:
        for parity in product((0,1), repeat=3):
            erased = {(x,mu) for x in sites
                      if tuple(z%2 for i,z in enumerate(x) if i != mu) == parity}
            assert len(erased)*8 == n**4
            assert all(len(erased.intersection(cube)) == 1 for cube in cubes)
            assert all(not (erased & adj[e]) for e in erased)
            assert max(len(a & erased) for a in adj.values()) == 2

    # Diagonal link angles in units pi/n^2, check all flux representatives.
    planes = list(combinations(axes,2))
    for bits in product((0,1), repeat=6):
        theta = dict.fromkeys(edges,0)
        flux = dict(zip(planes,bits,strict=True))
        for (i,j), bit in flux.items():
            if bit:
                for x in sites:
                    theta[x,j] += x[i]
                    if x[i] == n-1:
                        theta[x,i] -= x[j]*n
        for x,i,j,(e,f,g,h) in faces:
            curl = theta[e]+theta[f]-theta[g]-theta[h]
            assert curl == flux[i,j]*(1-n**2*(x[i] == x[j] == n-1))
    return len(faces), 32, 64


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def mul(a, x):
    return tuple(a*b for b in x)


def axis(sign, j, m=300):
    u = F(sign, m)
    return ((1-u*u)/(1+u*u),)+tuple(2*u*(i == j)/(1+u*u) for i in range(3))


def kkt(staples, weights):
    assert sum(weights) == 1 and min(weights) >= 0
    assert all(dot(s,s) == 1 and 2*(1-s[0]) <= eps**2 for s in staples)
    center = tuple(dot(column, weights) for column in zip(*staples,strict=True))
    f = dot(center, center)+kappa*dot(weights,weights)
    for s,w in zip(staples,weights,strict=True):
        assert dot(s,center)+kappa*w >= f
        assert not w or dot(s,center)+kappa*w == f
        # Squared normalized cap and the energy comparison, without square roots.
        assert dot(s,center) > 0
        assert dot(s,center)**2 >= (1-cap**2/2)**2*dot(center,center)
    assert center[0] > 0 and all(x == 0 for x in center[1:])
    # Here the normalized center equals the identity original link.
    old = [1-s[0] for s in staples]
    new = [1-dot(s,center)/center[0] for s in staples]
    assert max(new) <= 4*max(old) and sum(new) <= 24*sum(old)
    for signs in product((1,-1), repeat=6):
        lifts = [mul(s,x) for s,x in zip(signs,staples,strict=True)]
        aligned = [mul(1 if dot(lifts[0],x)>0 else -1,x) for x in lifts]
        assert aligned == [mul(signs[0],x) for x in staples]


def mixture():
    # A common design, unequal weights, correlated X sign and Y score.
    labels = (1, 2, 5, 6)
    size, bins = 2, 4
    cases = 0
    for h,chi in product((0,1), (1,-1)):
        r = h+2
        rows = []
        for i,k in enumerate(labels):
            choices = list(combinations(range(k),size))
            for design in choices:
                w = F((1+i)*bins**size, comb(6,size))
                tau = (-1)**i if h else 1
                x,y = sum(design)-i**2, sum(design)**2+3*i
                rows.append((w,tau,F(tau*h,2),F(chi*r,2),x,y))
                assert 1 <= chi*(rows[-1][3]-rows[-1][2]) <= 1+h
            assert sum(0 in z for z in choices)*k == size*len(choices)
        z = sum(row[0] for row in rows)
        gap = sum(w*(x-y) for w,t,qx,qy,x,y in rows)/z

        def cov(sub, test):
            mass = 2*sum(row[0] for row in sub)
            data = [(w/mass,test(q),s) for w,t,qx,qy,x,y in sub
                    for q,s in [(qx,x),(qy,y)]]
            return sum(p*a*b for p,a,b in data)-sum(p*a for p,a,b in data)*sum(
                p*b for p,a,b in data)

        assert -4*cov(rows,lambda q: (4*q*q-h*h)/(r*r-h*h)) == gap
        split = 0
        for tau in {row[1] for row in rows}:
            sub = [row for row in rows if row[1] == tau]
            prob = sum(row[0] for row in sub)/z
            split -= 4*prob*cov(sub,lambda q: chi*q)/F(r-chi*tau*h,2)
        assert split == gap
        cases += 1
    return cases


kkt([axis(s,j) for j in range(3) for s in (1,-1)], [F(1,6)]*6)
kkt([axis(1,0), axis(-1,0)]+[axis(0,0)]*4, [F(1,2)]*2+[0]*4)
print("Z1-Z9 collar, sites (faces, masks, fluxes), staple KKT, signed mixtures",
      [incidence(n) for n in (4,6)], 2*64, mixture())
