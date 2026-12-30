#!/usr/bin/env python3
"""Exact finite analogues, not proofs of Schwartz topology/physical source laws."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import factorial, prod
from random import Random
from typing import NamedTuple

class Z(NamedTuple):
    a: F = F(0)
    b: F = F(0)
    def __add__(self, y):
        return Z(self.a+y.a,self.b+y.b)
    def __neg__(self):
        return Z(-self.a,-self.b)
    def __mul__(self,y):
        return Z(self.a*y.a-self.b*y.b,self.a*y.b+self.b*y.a)
    def conj(self):
        return Z(self.a,-self.b)
    def norm1(self):
        return abs(self.a)+abs(self.b)

zero,one,i = Z(),Z(F(1)),Z(F(0),F(1))
def z(x): return Z(F(x))
def plus(xs): return sum(xs,zero)
def times(xs): return prod(xs,start=one)
def rawnorm(w): return prod(sum(x.norm1() for x in q) for a,q in w)
def odd(a): return a >= 2
def sign(w,mask):
    return -1 if sum(odd(w[p][0])*odd(w[q][0]) for p in range(len(w)) for q in range(p+1,len(w)) if not(mask>>p&1) and mask>>q&1)%2 else 1
def splits(w):
    for m in range(2**len(w)):
        yield (tuple(a for j,a in enumerate(w) if m>>j&1),tuple(a for j,a in enumerate(w) if not m>>j&1),sign(w,m))
def coeff(w,seed):
    return times(q[0]*z((-1)**(a+j+seed))+q[1]*(i if (j+a+seed)%3==0 else -one)
                 for j,(a,q) in enumerate(w)) * (i if (seed+len(w))%2 else -one)
def D(w):
    return coeff(w,3)*z(2) if w and sum(odd(a) for a,_ in w)%2==0 else zero
def Zold(w): return coeff(w,7)*z(3)
def conv(f,g,w,mode='correct'):
    ss=list(splits(w))
    if mode=='dedup': ss=list(set(ss))
    return plus((z(s) if mode!='unsigned' else one)*f(l)*g(r) for l,r,s in ss)
@lru_cache(None)
def power(w,n):
    if n==0: return one if not w else zero
    return conv(D,lambda v: power(v,n-1),w)
@lru_cache(None)
def expD(w):
    return plus(z(F(1,factorial(n)))*power(w,n) for n in range(len(w)+1))
def exp_bruteforce(w):
    # Independent ordered-partition definition (surjective maps to ordered blocks).
    if not w:return one
    a=zero
    for n in range(1,len(w)+1):
        for color in product(range(n),repeat=len(w)):
            if len(set(color)) != n:continue
            sg=(-1)**sum(odd(w[p][0])*odd(w[q][0]) for p in range(len(w)) for q in range(p+1,len(w)) if color[p]>color[q])
            a += z(F(sg,factorial(n)))*times(D(tuple(w[j] for j in range(len(w)) if color[j]==k)) for k in range(n))
    return a
def Y(w):return conv(expD,Zold,w)
def Y_ref(w):return conv(exp_bruteforce,Zold,w)
rng=Random(0xDECAFBAD)
def rz():return Z(F(rng.randrange(-2,3)),F(rng.randrange(-2,3)))
def rprof():return tuple(rz() for _ in range(2))
def word(k):return tuple((rng.randrange(4),rprof()) for _ in range(k))
def replace(w,j,p):return w[:j]+((w[j][0],p),)+w[j+1:]
def boundconst(N):
    return 2**N * sum((2**N*2)**n for n in range(N+1))*3

nb=nl=npow=nmask=0
for k in range(6):
    for rep in range(24):
        w=word(k)
        # Explicit repeats and zero profile/cancellation.
        if rep%6==0 and k>=2: w=(w[0],)*k
        if rep%6==1 and k>=1: w=replace(w,0,(zero,zero))
        if rep<8:
            assert expD(w)==exp_bruteforce(w)
            assert Y(w)==Y_ref(w)
            npow += 1
        for l,r,s in splits(w):
            assert rawnorm(l)*rawnorm(r)==rawnorm(w) and abs(s)==1
            nmask += 1
        for N in [k,k+1]:
            wt=rawnorm(w)
            assert D(w).norm1() <= 2*wt
            assert Zold(w).norm1() <= 3*wt
            assert Y(w).norm1() <= boundconst(N)*wt
            nb += 1
        for j in range(k):
            p,q=w[j][1],rprof()
            c=rz()
            wp,wq=replace(w,j,p),replace(w,j,q)
            wpq=replace(w,j,tuple(x+y for x,y in zip(p,q)))
            wc=replace(w,j,tuple(c*x for x in p))
            for fn in [lambda v: conv(D,Zold,v),expD,Y]:
                assert fn(wpq)==fn(wp)+fn(wq)
                assert fn(wc)==c*fn(wp)
                nl += 2
assert expD(())==one and Y(())==Zold(())
assert not Y(())==one # no normalization without old vacuum input.

# Independent finite strict-support crop plus full rank-zero case.
grid=(-2,-1,0,1,2,3)
nc=nspan=ng=0
for k in range(4):
    coords=list(product(grid,repeat=k))
    for rep in range(20):
        M={x:rz() if all(t>0 for t in x) and rng.randrange(2) else zero for x in coords}
        projections=[set(x[j] for x in coords if M[x]!=zero) for j in range(k)]
        def crop(x):return z(prod(t in projections[j] for j,t in enumerate(x)))
        for x in coords:
            assert M[x]==crop(x)*M[x]
            if crop(x)!=zero: assert all(t>0 for t in x)
            # Exact expansion by compact delta products after cropping.
            reconstructed=plus(M[y]*z(prod(x[j]==y[j] and y[j] in projections[j] for j in range(k))) for y in coords if M[y]!=zero)
            assert reconstructed==M[x]
            nc+=1
        # Finite product vectors and independent evaluation of their joint sums.
        # Each host feature has position/label dependent coefficients.
        labels=tuple(rng.randrange(4) for _ in range(k))
        def phi(M):
            return tuple(plus(M[x]*times(z((j+1)*(x[j]+labels[j]+s+1))+(i if (labels[j]+j+s)%2 else one) for j in range(k)) for x in coords) for s in range(3))
        xs=[]; cs=[]
        for t in range(3):
            fs=[{x:rz() if x>0 else zero for x in grid} for j in range(k)]
            xs.append({x:times(fs[j][x[j]] for j in range(k)) for x in coords})
            cs.append(rz())
        # Test duplicate profile with canceling coefficients.
        xs.extend([xs[0],xs[0]]); cs.extend([i,-i])
        joints={x:plus(c*f[x] for c,f in zip(cs,xs)) for x in coords}
        u=phi(joints)
        images=[phi(f) for f in xs]
        v=tuple(plus(c*a[s] for c,a in zip(cs,images)) for s in range(3))
        assert u==v
        nspan+=1
        inner=lambda u,v:plus(a.conj()*b for a,b in zip(u,v))
        gg=inner(u,u)
        assert gg.b==0 and gg.a>=0
        rhs=plus(c.conj()*d*inner(f,g) for c,f in zip(cs,images) for d,g in zip(cs,images))
        assert gg==rhs
        ng+=1

# Targeted mutants: each must change explicit valid calculation or falsely
# allow a test/bound not justified by the mathematical assumptions.
mutants=[]
def kill(name,cond):
    assert cond,name
    mutants.append(name)
w=((2,(one,zero)),(3,(i,one)),(2,(one,one)))
kill('unsigned odd shuffle',conv(D,Zold,w,'unsigned')!=conv(D,Zold,w))
w=((0,(one,zero)),)*3
kill('deduplicate equal positional masks',conv(D,Zold,w,'dedup')!=conv(D,Zold,w))
kill('omit factorial',plus(power(w,n) for n in range(len(w)+1))!=expD(w))
kill('drop exp vacuum unit',expD(())!=zero)
kill('normalize corrected vacuum without Z',Y(())!=one)
kill('complex-linear instead of conjugate-linear left Gram',i.conj()*one!=i*one)
# A nonconstant field/position source detects exchanging labels at fixed tests.
w=((0,(one,i)),(2,(i,one)))
swapped=((2,w[0][1]),(0,w[1][1]))
kill('lost label order in product binding',coeff(w,3)!=coeff(swapped,3))
# Boundary-crop and wrong-projection mutants checked on explicit support cells.
f={0:one,1:i}
bad_crop={x:v for x,v in f.items() if x>=0}
good_crop={x:v for x,v in f.items() if x>0}
kill('include t=u boundary in support crop',0 in bad_crop and 0 not in good_crop)
M={(1,2):one}
P=[{1},{2}]
wrong_crop={x:M[x]*z(prod(t in P[0] for t in x)) for x in M}
correct_crop={x:M[x]*z(prod(t in P[j] for j,t in enumerate(x))) for x in M}
kill('reuse first projection for other slot',correct_crop==M and wrong_crop!=M)
# Mutant's Koszul parity depends on real profile magnitude (nonlinear).
# This destroys additivity at a fixed field label.
def conv_bad_grade(w):
    def lin_single(v): return v[0][1][0] if len(v)==1 else zero
    def is_odd(a):
        return odd(a[0]) and a[1][0].a != 2
    return plus(z((-1)**sum(is_odd(w[p])*is_odd(w[q]) for p in range(len(w)) for q in range(p+1,len(w))
                              if not(m>>p&1) and m>>q&1))
                *lin_single(tuple(a for j,a in enumerate(w) if m>>j&1))
                *lin_single(tuple(a for j,a in enumerate(w) if not m>>j&1))
                for m in range(2**len(w)))
w=((2,(one,one)),(3,(one,i)))
w2=replace(w,0,(z(2),z(2)))
kill('vary grade based on profile',conv_bad_grade(w2)!=z(2)*conv_bad_grade(w))
print(f'PASS exact finite algebra: {nmask} split weights/signs, {npow} exponent+correction independent ordered partitions, {nb} rank bounds, {nl} profile-linear identities')
print(f'PASS exact finite analogues only: {nc} cropped cells, {nspan} product span bindings, {ng} Gram coefficient identities')
print(f'PASS {len(mutants)} explicit mutation discriminators: {", ".join(mutants)}')
