"""Exact centered cross against the disjoint cut, and a separate flat AP test."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

q = run_path(str(Path(__file__).resolve().parents[1] / "check.py"))
pf, C, J, I, orientation = (q[k] for k in ("pfaffian","C","J","identity","orientation"))


def cuts():
    m = q["m"]
    cases = 0
    for zp, zm in [(0,0),(1,1),(2,0),(0,2),(2,2)]:
        D = I.copy()
        zeros = [*range(2*zp), *range(6, 6+2*zm)]
        for j in zeros:
            D[j,j] = 0
        blocks = [q["block1"],q["block2"]][:3-max(zp,zm)]
        for k, (c,t) in enumerate(blocks):
            for b in [0,1]:
                i, j = 2*(zp+k)+b, 6+2*(zm+k)+b
                D[i,i] = D[j,j] = c*c
                D[i,j], D[j,i] = c*t, -c*t
        DD = D.T*D
        mass = s.expand(pf(C*(D+m*(I-D)))/orientation)
        p = mass.subs(m,0)
        assert mass.coeff(m,zp+zm) == s.prod(c*c for c,_ in blocks)
        def word(rows):
            R = s.Matrix.vstack(*rows)
            bordered = (C*D).row_join(-R.T).col_join(R.row_join(R*C*R.T))
            return s.expand(pf(bordered)/orientation)
        f = s.Matrix([[1+s.I,2,0,3,1,1,0,0,0,0,0,0]])
        g = s.Matrix([[0,0,0,0,0,0,1,1,1-s.I,0,-1,2]])
        bar_f, bar_g = f.conjugate()*J, g.conjugate()*J
        square = -word([f,bar_f,g,bar_g])
        assert square >= 0
        if (zp,zm)==(1,1):
            assert square > 0 and p == 0
        if not zeros:
            assert s.expand(p*square-abs(word([f,g]))**2-abs(word([f,bar_g]))**2)==0
        for mask in product([0,1], repeat=len(set(DD.diagonal()))):
            choice = dict(zip(sorted(set(DD.diagonal())), mask))
            E = s.diag(*(choice[c] for c in DD.diagonal()))
            H = I-E
            cross = -word([f*E,bar_f*H,g*E,bar_g*H])
            lo, hi = word([f*E,g]), word([f*H,g])
            assert s.expand(lo+hi-word([f,g]))==0
            if zeros:
                assert (lo,hi,cross)==(0,0,0)
            else:
                assert s.expand(cross*p-lo*hi.conjugate())==0
                M = D.inv()-I
                weights = s.diag(*(int(c!=1) for c in DD.diagonal()))
                inv = (M+I-weights).inv()*weights
                rhs = f*M*E*inv*(-C)*(g*M).T
                assert s.expand(rhs[0]*p-lo)==0
            cases += 1
    print("exact rank, centered disjoint cross and inverse placement cases", cases)


def flat():
    from collections import Counter
    import numpy as np
    z = s.Symbol("z")
    for m, M in [(96,3),(96,9),(288,27)]:
        n = m*M
        r, t = n//8, n//4
        wave = Counter({0:1})
        for _ in range(8):
            out = Counter()
            for k, w in wave.items():
                for u in range(-(M//2),M//2+1):
                    out[k+u] += w
            wave = out
        assert sum(wave.values())==M**8
        assert max(wave)==4*(M-1)==-min(wave)
        powers = s.Poly.from_dict({(i,):1 for i in range(n)}, z)
        assert (powers*(s.Poly(z-1,z))) == s.Poly(z**n-1,z)
        for x in (r,t):
            assert all(1 <= x-l < n for l in wave)
            assert sum(w*(1 <= x-l < n) for l,w in wave.items())==M**8
        # A complete centered box and retained transverse-plane sum select
        # exactly the principal effective momentum. The other three box
        # factors cannot revive any nonzero alias.
        residues = Counter((x*M+d)%n for x in range(m)
                           for d in range(-(M//2),M//2+1))
        assert len(residues)==n and set(residues.values())=={1}
        for j in [-1,1]:
            assert all((2*l+1+j)%2 == 0 for l in range(n))
            assert {((2*l+1+j)//2)%n for l in range(n)} == set(range(n))
        eps=.0625
        expected=(np.sin(eps/4)-np.sin(eps/8))/n/np.tan(eps/(2*n))
        expected*=(np.sinc(M*eps/(2*n*np.pi))/np.sinc(eps/(2*n*np.pi)))**8
        trace=0j
        for j in (-1,1):
            k=(2*np.pi*np.arange(-n//2,n//2)-j*eps)/n
            weights=(np.sinc(M*k/(2*np.pi))/np.sinc(k/(2*np.pi)))**8
            vals=-1j/np.tan(k/2)*weights
            def components(x):
                return vals*np.exp(-1j*x*k)/n
            a, b = components(r), components(t)
            target = 2/(np.exp(-1j*j*eps)-1)
            assert max(abs(sum(a)-target),abs(sum(b)-target))<1e-11
            mask=abs(np.sin(k/2)) < eps/n
            assert mask.sum()==1
            trace+=sum((a-b)[mask])/2
        assert abs(trace-expected)<1e-12 and .24 < trace.real < .26
        print("flat m,M",m,M,"full difference zero, low/wave",round(trace.real,9))


def prices():
    theta, eta = F(1,100), F(1,1000)
    r = 5*theta+eta
    assert 2*r+2*theta+F(8,1000)==F(13,100)
    assert r+2*theta+F(9,1000)==F(8,100)
    assert theta+r == F(61,1000)
    assert 1+theta+(theta+r)/2==F(10405,10000)
    assert 2-theta-r==F(1939,1000)
    assert 4-2*theta-2*r==F(3878,1000)
    rhat = 4*theta+eta
    assert 1+theta+rhat/2 == F(10305,10000)
    assert 2*rhat+2*theta+F(8,1000) == F(11,100)
    assert rhat+2*theta+F(9,1000) == F(7,100)
    assert 2-theta-rhat == F(1949,1000)
    assert 4-2*theta-2*rhat == F(3898,1000)
    print("exact powers OK")


if __name__=="__main__":
    cuts()
    flat()
    prices()
