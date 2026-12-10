#!/usr/bin/env python3
"""Exact original clock-forward curvature clover geometry and Gauss sewing.
Finite algebra only: not a hard thermal bound or a continuum proof."""
from fractions import Fraction as R
from random import Random
import sympy as S
rng=Random(117036)
one=(R(1),R(0),R(0),R(0))
def mul(A,B):
    w,x,y,z=A; t,p,q,r=B
    return (w*t-x*p-y*q-z*r,w*p+x*t+y*r-z*q,w*q+y*t+z*p-x*r,w*r+z*t+x*q-y*p)
def inv(A):return (A[0],-A[1],-A[2],-A[3])
def ch(*L):
    o=one
    for x in L:o=mul(o,x)
    return o
def unit():
    v=[rng.randrange(-4,5) for _ in range(3)]; d=1+sum(i*i for i in v)
    return (R(2-d,d),*(R(2*i,d) for i in v))
def T(a):return tuple(R(j==a+1,2) for j in range(4))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def add(*xs):return tuple(sum(z) for z in zip(*xs))
def neg(q):return tuple(-z for z in q)
def adj(g,h):return ch(g,h,inv(g))
def face(q):return tuple(z/2 for z in q[1:])  # original (U-U^-1)/8, basis T_a
def pder(h,g,inc,a):
    return (ch(h,T(a),inv(g)) if inc else ch(T(a),h,inv(g)))[0]

nface=nforce=0
for it in range(32):
    # Sites x=0 and its three outgoing and incoming neighbors, 4 clock slices.
    G={(t,x):unit() for t in range(-1,3) for x in range(7)}
    U={(t,d,e):unit() for t in range(-1,3) for d in range(3) for e in (0,1)}
    def ends(d,e):return (2*d+2,0) if e else (0,2*d+1)
    def sp(t,d,e):
        x,y=ends(d,e);return ch(G[t,x],U[t,d,e],inv(G[t,y]))
    def tm(t,x):return ch(G[t,x],inv(G[t+1,x]))
    def faces(t,d):
        o,i=2*d+1,2*d+2
        qfout=ch(tm(t,0),sp(t+1,d,0),inv(tm(t,o)),inv(sp(t,d,0)))
        qpout=ch(sp(t,d,0),inv(tm(t-1,o)),inv(sp(t-1,d,0)),tm(t-1,0))
        qpin=ch(inv(tm(t-1,0)),inv(sp(t-1,d,1)),tm(t-1,i),sp(t,d,1))
        qfin=ch(inv(sp(t,d,1)),tm(t,i),sp(t+1,d,1),inv(tm(t,0)))
        return [adj(inv(G[t,0]),q) for q in (qfout,qpout,qpin,qfin)]
    for s in range(3):
        f0=faces(0,s);f1=faces(1,s)
        assert f0[0]==f1[1] and f0[3]==f1[2]  # common forward/back pair
        # Nontrivial temporal frames, transformed to common frame.
        xi=add(*(neg(face(q)) for q in f0),*(face(q) for q in f1))
        pminus=tuple(sum(pder(U[0,s,e],U[-1,s,e],e,a) for e in (0,1)) for a in range(3))
        pplus=tuple(sum(pder(U[2,s,e],U[1,s,e],e,a) for e in (0,1)) for a in range(3))
        assert xi==add(pminus,neg(pplus))
        nface+=1
        # Differentiate raw central plaquette in original gauge. Axis at x transformed
        # by G[0,0], so variation of forward temporal link is T_a * L.
        for a in range(3):
            gen=adj(G[0,0],T(a)); L=tm(0,0); dL=mul(gen,L)
            dLin=neg(mul(inv(L),gen))
            # Product of every affected trace, derivative of its log Wilson kernel.
            force=R(0)
            for d in range(3):
                o,i=2*d+1,2*d+2
                force+=ch(dL,sp(1,d,0),inv(tm(0,o)),inv(sp(0,d,0)))[0]
                # Incoming temporal plaquette based at incoming neighbor.
                force+=ch(tm(0,i),sp(1,d,1),dLin,inv(sp(0,d,1)))[0]
            gauss=sum(pder(U[1,d,0],U[0,d,0],0,a)-pder(U[1,d,1],U[0,d,1],1,a) for d in range(3))
            assert force==gauss
            nforce+=1
        g=tuple(sum(pder(U[1,d,0],U[0,d,0],0,a)-pder(U[1,d,1],U[0,d,1],1,a) for d in range(3)) for a in range(3))
        assert dot(g,xi)==dot(g,pminus)-dot(pplus,g)

# Finite physical spin-one x spin-one singlet, including a trivial state.
I3=S.eye(3); I=S.eye(10); z=S.zeros(1)
L=[]
for a in range(3):
    d=S.zeros(3);d[(a+1)%3,(a+2)%3]=-1;d[(a+2)%3,(a+1)%3]=1;L.append(d)
G=[S.diag(S.kronecker_product(d,I3),z) for d in L]
Q=[S.diag(S.kronecker_product(I3,d),z) for d in L]
# P transforms as vector; same color G,P may be equal in this angular control.
P=G
s=S.Matrix([int(i in (0,4,8)) for i in range(10)]); vac=S.Matrix([int(i==9) for i in range(10)])
Pi=s*s.T/3+vac*vac.T
assert all(Pi*(g+q)==S.zeros(10) and (g+q)*Pi==S.zeros(10) for g,q in zip(G,Q))
def so(seq):return sum(seq,S.zeros(10))
def comm(a,b):return a*b-b*a
nsew=nproduct=0
for it in range(1,9):
    J=I+S.Rational(it,9)*s*vac.T
    C=J*J.T
    Khalf=S.diag(*([S.Integer(2)]*9+[S.Integer(3)])); K=Khalf**2; X=Khalf*C*Khalf
    assert comm(C,Pi)==S.zeros(10)
    assert all(comm(C,g+q)==S.zeros(10) for g,q in zip(G,Q))
    assert all(comm(K,p)==S.zeros(10) and comm(K,q)==S.zeros(10) for p,q in zip(P,Q))
    A=so(g*C*p for g,p in zip(G,P)); B=so(p*C*g for p,g in zip(P,G))
    Y=so(q*C*p for q,p in zip(Q,P)); Z=so(p*C*q for p,q in zip(P,Q))
    assert Pi*(A+Y)*Pi==S.zeros(10)
    assert Pi*(B+Z)*Pi==S.zeros(10)
    assert Pi*Y*Pi != S.zeros(10)
    assert so(Pi*q*Pi*C*Pi*p*Pi for q,p in zip(Q,P))==S.zeros(10)
    SA=so(q*X*p for q,p in zip(Q,P)); SB=so(p*X*q for p,q in zip(P,Q)); V=so(p*q for p,q in zip(P,Q))
    assert SA.T==SB
    assert SA+SB==V*X+X*V-so(comm(q,comm(p,X)) for p,q in zip(P,Q))
    assert SA-SB==comm(V,X)-so(q*comm(p,X)+comm(p,X)*q for p,q in zip(P,Q))
    assert Khalf*Y*Khalf==SA and Khalf*Z*Khalf==SB
    assert so(g*K*C*p*K for g,p in zip(G,P))==K*A*K
    assert so(p*K*C*g*K for p,g in zip(P,G))==K*B*K
    for n in (2,3,4):
        assert S.trace(Pi*X**(n-1)*SA)==S.trace(Pi*X**(n-1)*SB)
        nsew+=1
    # Two disjoint anchor copies: correct complete coincident product and exterior
    # projection factorization; independently test mixed placement order.
    for left,right in ((A,B),(A,A),(B,A),(B,B)):
        assert (S.kronecker_product(Pi*left*Pi,Pi*right*Pi)
                == S.kronecker_product(Pi,Pi)*S.kronecker_product(left,right)*S.kronecker_product(Pi,Pi))
        nproduct+=1
print(f"PASS {nface} rational common-frame clover differences; {nforce} actual raw nontrivial temporal-link Jacobian derivatives; {nsew} original-style two-placement thermal traces and projected charged veto; {nproduct} disjoint complete site products.")
