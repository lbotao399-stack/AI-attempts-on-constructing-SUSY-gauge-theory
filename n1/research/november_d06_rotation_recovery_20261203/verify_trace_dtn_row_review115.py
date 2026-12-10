#!/usr/bin/env python3
"""Independent finite checks of the exact R115 mixed relative shift row algebra."""
from fractions import Fraction as Q
from itertools import product
from math import comb

def plus(a,b):
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
def neg(a):
    return tuple(tuple(-x for x in r) for r in a)
def minus(a,b):
    return plus(a,neg(b))
def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,s)) for s in zip(*b)) for r in a)
def scale(k,a):
    return tuple(tuple(k*x for x in r) for r in a)
def trans(a): return tuple(zip(*a))
def inv(a):
    (x,y),(z,w)=a
    d=x*w-y*z
    assert d
    return ((w/d,-y/d),(-z/d,x/d))
def mv(a,v): return tuple(sum(x*y for x,y in zip(r,v)) for r in a)
def dot(v,w): return sum(x*y for x,y in zip(v,w))
def sv(k,v): return tuple(k*x for x in v)
def vvminus(v,w): return tuple(x-y for x,y in zip(v,w))

# A finite 2-link product Haar analog (uniform counting measure), with
# explicitly separable square-root gauge scalar and genuinely noncommuting Fock
# factors. This tests the exact algebra, NOT the distant analytical estimate.
shape=(4,5)
sites=list(product(*map(range,shape)))
def shift(u,e,s):
    p=list(u); p[e]=(p[e]+s)%shape[e]; return tuple(p)
def V(u):
    x,y=u
    return Q(2+x,1)*Q(4+y,2) # sqrt(v)=Ve*Vf
def JF(u):
    x,y=u
    return ((Q(2+x), Q(1+y,3)),(Q(2*x+y+1,7), Q(5+y)))
def J(u): return scale(V(u),JF(u))
def a(u,e,s,kind,subtract_scalar=False):
    # coeff T_e(s) in J^-1 T J or J* T J^-*.
    Jx=JF if subtract_scalar else J
    K0,K1=Jx(u),Jx(shift(u,e,s))
    return mul(inv(K0),K1) if kind==1 else mul(trans(K0),inv(trans(K1)))
def eta(i,u):
    x,y=u
    return (Q((i+1)*(x+1),y+1),Q((x+y+1)*(i+2),x+2)-Q(2*i+y,7))

factor=split=samesign=nearby=nonzero=0
for s,t,e,f in product(range(-2,3),range(-2,3),range(2),range(2)):
    if e==f: continue
    for kind1,kind2 in product((-1,1),repeat=2):
        for u in sites:
            us,ut=shift(u,e,s),shift(u,f,t)
            direct=minus(mul(a(u,e,s,kind1),a(us,f,t,kind2)),
                         mul(a(u,f,t,kind2),a(ut,e,s,kind1)))
            w=minus(mul(a(u,e,s,kind1,True),a(us,f,t,kind2,True)),
                    mul(a(u,f,t,kind2,True),a(ut,e,s,kind1,True)))
            alpha=(V(us)/V(u))**kind1; delta=(V(ut)/V(u))**kind2
            assert direct==scale(alpha*delta,w)
            assert shift(us,f,t)==shift(ut,e,s)
            factor+=1
            if kind1==kind2:
                assert direct==((Q(0),Q(0)),(Q(0),Q(0)))
                samesign+=1
            else:
                nonzero+=direct!=((Q(0),Q(0)),(Q(0),Q(0)))
        # Verify exact shifted quadratic form with independent vectors.
        for i in range(3):
            lhs=rhs=Q(0)
            for u in sites:
                us,ut=shift(u,e,s),shift(u,f,t)
                direct=minus(mul(a(u,e,s,kind1),a(us,f,t,kind2)),
                             mul(a(u,f,t,kind2),a(ut,e,s,kind1)))
                lhs+=dot(eta(i,u),mv(direct,eta(i,shift(us,f,t))))
            for v in sites:
                u=shift(v,e,-s); ut=shift(u,f,t)
                vt=shift(v,f,t)
                w=minus(mul(a(u,e,s,kind1,True),a(v,f,t,kind2,True)),
                        mul(a(u,f,t,kind2,True),a(ut,e,s,kind1,True)))
                alpha=(V(v)/V(u))**kind1; delta=(V(vt)/V(v))**kind2
                rhs+=dot(sv(alpha,eta(i,u)),mv(w,sv(delta,eta(i,vt))))
            assert lhs==rhs
            split+=1
assert nonzero>0

# Independent even averaging algebra: axes vanish for every monomial s^a t^b
# with a,b>=1. Exact mixed paired differentiation equals s² t² times a
# bounded-polynomial expression. Triangular moments are explicit.
paired=0
for a,b,s,t in product(range(1,11),range(1,11),[Q(1,15),Q(2,9),Q(2,5)],[Q(1,7),Q(3,16),Q(2,5)]):
    even=(s**a+(-s)**a)*(t**b+(-t)**b)/4
    def pair(k,h):
        return (k*(k-1)*h**k/((k-1)*k)) if k%2==0 else Q(0)
    assert even==pair(a,s)*pair(b,t)
    assert abs(even)<=s*s*t*t
    paired+=1

# Noncommuting relative double commutator algebra for arbitrary rational
# matrices A (not assumed normal) using formal transpose as adjoint.
algebra=0
for a,b,c,d in product(range(-2,3),repeat=4):
    A=((Q(a,3),Q(b,5)),(Q(c,7),Q(d,11)))
    As=trans(A)
    B=scale(Q(1,2),plus(A,As)); U=scale(Q(1,2),minus(A,As))
    lhs=minus(plus(mul(A,A),mul(As,As)),scale(2,mul(A,As)))
    rhs=plus(scale(4,mul(U,U)),scale(2,minus(mul(B,U),mul(U,B))))
    assert lhs==rhs
    algebra+=1
print(f"PASS independent {factor} factored relative shifts, {samesign} exact same-sign commutations, {nonzero} nonzero mixed controls, {split} exact Haar-shifted quadratic forms, {paired} double angular even-pair fixtures, {algebra} skew-square commutator identities")
