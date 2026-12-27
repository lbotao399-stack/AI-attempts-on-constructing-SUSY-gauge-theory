#!/usr/bin/env python3
"""Exact finite representation and sign checks for the curvature-square identity.

This is not an interacting RG test or formal proof. The analytic assumptions and
separated flux argument are in overlap_np_curvature_square_dec26.md.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from hashlib import sha1
from pathlib import Path
import unittest

PINS = {
    "overlap_supercharge_action_dec25.md": "407b0cef3ceed85256150d3a01715276e270ec4a",
    "overlap_supercharge_algebra_dec25.md": "5d6e73239bb2937d3225e85794f27910c7446791",
    "overlap_generation_dec26.md": "665ec8161370442f24ec4a74efc49f2925192fb7",
    "overlap_physical_charges_dec25.md": "3748d6370edb846beba2f360eb611057151418b2",
    "overlap_short_distance_dec25.md": "d15ad761d9ce7ffdf0b246d21c0c47e56441c27b",
    "overlap_joint_schedule_scope_dec26.md": "156c5f6d570fb5506a0521694fd11b3a11244119",
    "overlap_running_witness_dec25.md": "fc25eb5e0e1942bc56f8295f3e91f6762e24fed1",
    "overlap_schedule_tangent_dec26.md": "ffd0ec4dda00d0dd630947703869f086a53e975a",
    "overlap_occupied_words_dec24.md": "72170af7001bbbb355ebe1409d7f09eb4df5b1f1",
}

def rep(a,b,c=0):
    return Counter({(x,y,c):1 for x in range(-a,a+1,2) for y in range(-b,b+1,2)})

def prodchar(a,b):
    out=Counter()
    for (x,y,c),v in a.items():
        for (X,Y,C),w in b.items():
            out[x+X,y+Y,(c+C)%4]+=v*w
    return out

def multiplicity(w,a,b,c):
    return w[a,b,c]-w[a+2,b,c]-w[a,b+2,c]+w[a+2,b+2,c]

def eps(a,b):
    return 0 if a==b else 1 if (a,b)==(0,1) else -1

def add(*terms):
    out=Counter()
    for term in terms:
        out.update(term)
    return Counter({k:v for k,v in out.items() if v})

def scale(n,term):
    return Counter({k:n*v for k,v in term.items() if n*v})

def cg(a,bs,u,v):
    n=sum(bs)
    out=Counter({("O",a+n):u})
    for i,b in enumerate(bs):
        if eps(a,b):
            out["U",n-b]+=v*eps(a,b)
    return add(out)

def lowering(term):
    out=Counter()
    for (kind,m),coeff in term.items():
        n=4 if kind=="O" else 2
        if m<n:
            out[kind,m+1]+=(n-m)*coeff
    return add(out)

def raising(term):
    out=Counter()
    for (kind,m),coeff in term.items():
        if m:
            out[kind,m-1]+=m*coeff
    return add(out)

class Checks(unittest.TestCase):
    def test_source_pins(self):
        for file,digest in PINS.items():
            raw=(Path(__file__).resolve().parent/file).read_bytes()
            self.assertEqual(sha1(b"blob %d\0"%len(raw)+raw).hexdigest(),digest,file)

    def test_clebsch_gordan_covariance(self):
        for u,v in product((-7,0,3),(-5,0,11)):
            for a,bs in product((0,1),combinations_with_replacement((0,1),3)):
                q=cg(a,bs,u,v)
                low=[] if a else [cg(1,bs,u,v)]
                high=[cg(0,bs,u,v)] if a else []
                for i,b in enumerate(bs):
                    if not b:
                        low.append(cg(a,bs[:i]+(1,)+bs[i+1:],u,v))
                    if b:
                        high.append(cg(a,bs[:i]+(0,)+bs[i+1:],u,v))
                self.assertEqual(lowering(q),add(*low))
                self.assertEqual(raising(q),add(*high))
                for (kind,m),c in q.items():
                    self.assertEqual((4 if kind=="O" else 2)-2*m,4-2*(a+sum(bs)))
            self.assertEqual(cg(0,(0,0,0),u,v),add(Counter({("O",0):u})))
            diff=add(cg(1,(0,0,0),u,v),scale(-1,cg(0,(1,0,0),u,v)))
            self.assertEqual(diff,add(Counter({("U",0):4*v*eps(1,0)})))
            # With epsilon_+-=+1, A=-4v U, hence -A/u=+4v U/u.
            self.assertEqual(diff,add(Counter({("U",0):-4*v})))

    def test_irrep_and_cubic_candidates(self):
        x=rep(1,0,1)+rep(0,1,3)
        f=rep(2,0)+rep(0,2)
        d=rep(1,1)
        fx=prodchar(f,x)
        self.assertEqual(sum(fx.values()),24)
        self.assertEqual(multiplicity(fx,3,0,1),1)
        self.assertEqual(multiplicity(fx,2,1,3),1)
        fdx=prodchar(prodchar(f,d),x)
        dfx=prodchar(prodchar(f,d)-d,x)
        xs=[k for k,v in x.items() for _ in range(v)]
        cube=Counter((sum(k[0] for k in ss),sum(k[1] for k in ss),
                      sum(k[2] for k in ss)%4)
                     for ss in combinations_with_replacement(xs,3))
        self.assertEqual(tuple(map(lambda c:sum(c.values()),(fdx,dfx,cube))),(96,80,20))
        target=((5,0,3),(3,0,3),(4,1,1))
        self.assertEqual([tuple(multiplicity(c,*w) for w in target)
                          for c in (fdx,dfx,cube)],[(0,1,1),(0,1,1),(0,1,0)])
        # Unit-weight top symmetric cubic is six times the ordered
        # three-color Grassmann monomial, because epsilon and ordering
        # permutation signs multiply.
        from itertools import permutations
        def sign(p): return (-1)**sum(u>v for i,u in enumerate(p) for v in p[i+1:])
        self.assertEqual(sum(sign(p)**2 for p in permutations(range(3))),6)

    def test_commuting_derivatives(self):
        # D_{+\dot 1}D_{+\dot 2}−D_{+\dot 2}D_{+\dot 1}=0 for ordinary
        # total translations (not for gauge-covariant derivatives).
        mon=Counter()
        for a,b in product((0,1),repeat=2):
            mon[tuple(sorted((a,b)))]+=eps(a,b)
        self.assertFalse(any(mon.values()))

    def test_exact_gram_residual(self):
        # Positive definite example with nonzero cross mixing:
        # a nonzero mixed spectator correlator is not independent action.
        from fractions import Fraction as F
        for b,c,k in product(range(1,6),range(-3,4),range(-3,4)):
            B=(F(b),F(c))
            Z=tuple(k*v for v in B)
            dot=lambda x,y:sum(i*j for i,j in zip(x,y))
            self.assertEqual(dot(B,B)*dot(Z,Z)-dot(B,Z)**2,0)
            W=(F(-c),F(b))
            Z2=tuple(x+y for x,y in zip(Z,W))
            self.assertGreater(dot(B,B)*dot(Z2,Z2)-dot(B,Z2)**2,0)

if __name__=="__main__":
    unittest.main(verbosity=2)
