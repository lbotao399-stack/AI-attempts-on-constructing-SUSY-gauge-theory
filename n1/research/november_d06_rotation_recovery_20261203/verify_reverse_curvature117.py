#!/usr/bin/env python3
"""Exact central stored-edge cancellation and ordered reverse-clock curvature.
Finite algebra and quaternion geometry, not analytical uniformity."""
from fractions import Fraction as F
from random import Random
import sympy as S
rng=Random(117051)
one=(F(1),F(0),F(0),F(0))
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
    return (F(2-d,d),*(F(2*i,d) for i in v))
def T(a):return tuple(F(j==a+1,2) for j in range(4))
def adj(g,h):return ch(g,h,inv(g))
def face(q):return tuple(z/2 for z in q[1:])
def add(*xs):return tuple(sum(z) for z in zip(*xs))
def neg(x):return tuple(-z for z in x)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def pder(h,g,inc,a):
    return (ch(h,T(a),inv(g)) if inc else ch(T(a),h,inv(g)))[0]
def rotate(u,v):return adj(u,(F(0),*v))[1:]
ncentral=nforce=0
for it in range(40):
    # three spatial consecutive stored e-, e, e+; three clock slices.
    U={(t,e):unit() for t in (-1,0,1) for e in (-1,0,1)}
    G={(t,x):unit() for t in (-1,0,1) for x in (-1,0,1,2)}
    def sp(t,e):return ch(G[t,e],U[t,e],inv(G[t,e+1]))
    def tm(t,x):return ch(G[t,x],inv(G[t+1,x]))
    def faces(t,x):
        return (
           adj(inv(G[t,x]),ch(tm(t,x),sp(t+1,x),inv(tm(t,x+1)),inv(sp(t,x)))),
           adj(inv(G[t,x]),ch(sp(t,x),inv(tm(t-1,x+1)),inv(sp(t-1,x)),tm(t-1,x))),
           adj(inv(G[t,x]),ch(inv(tm(t-1,x)),inv(sp(t-1,x-1)),tm(t-1,x-1),sp(t,x-1))),
           adj(inv(G[t,x]),ch(inv(sp(t,x-1)),tm(t,x-1),sp(t+1,x-1),inv(tm(t,x)))))
    u=U[0,0];fx=faces(0,0);fy=faces(0,1)
    # Future outgoing at x = transported future incoming at y;
    # past outgoing at x = transported past incoming at y.
    assert fx[0]==adj(u,fy[3]) and fx[1]==adj(u,fy[2])
    xi=add(*(face(q) for q in fx),*(neg(rotate(u,face(q))) for q in fy))
    for lo in (-1,0):
        g,h=U[lo,0],U[lo+1,0]
        pL=tuple(pder(h,g,0,a) for a in range(3))
        pR=tuple(pder(h,g,1,a) for a in range(3))
        assert pL==rotate(u,pR)
        ncentral+=1
    p_all=[]
    for lo in (-1,0):
        p_in=tuple(pder(U[lo+1,-1],U[lo,-1],1,a) for a in range(3))
        p_out=tuple(pder(U[lo+1,1],U[lo,1],0,a) for a in range(3))
        p_all.append(add(p_in,neg(rotate(u,p_out))))
    assert xi==neg(add(*p_all))
    # Actual derivative of the central spatial link, in both cuts.
    d_minus=[];d_plus=[]
    for a in range(3):
        V=adj(G[0,0],T(a));e=sp(0,0);de=mul(V,e);deinv=neg(mul(inv(e),V))
        d_minus.append(ch(tm(-1,0),de,inv(tm(-1,1)),inv(sp(-1,0)))[0])
        d_plus.append(ch(tm(0,0),sp(1,0),inv(tm(0,1)),deinv)[0])
        assert d_minus[-1]==pder(U[0,0],U[-1,0],0,a)
        assert d_plus[-1]==-pder(U[1,0],U[0,0],0,a)
        nforce+=2
    assert -dot(add(d_minus,d_plus),xi)==dot(add(d_minus,d_plus),add(*p_all))

# Actual site structure: D on stored bond, P on distinct bond, M central
# multiplier on D bond (noncommuting with D), C whole positive density.
I2=S.eye(2); G=S.Matrix([[0,-1],[1,0]])
D=S.kronecker_product(G,I2,I2); P=S.kronecker_product(I2,G,I2)
M=S.kronecker_product(S.diag(1,3),I2,I2)
nsite=nrational=ncontact=0
def adjoint(A): return A.conjugate().T
def rand_diag_blocks():
    # Gauge coordinate basis diagonal, Fock positive and nonconstant.
    blocks=[]
    for _ in range(4):
        a,b=[S.Rational(rng.randint(1,4),5) for i in range(2)]
        J=S.Matrix([[1,a],[b,2]])
        blocks.append(J*J.T)
    return S.diag(*blocks)
for it in range(12):
    C=rand_diag_blocks()
    assert M*C==C*M and D*P==P*D and D*M!=M*D
    f=S.kronecker_product(S.diag(2,-1),S.diag(1,2),I2)
    source=-P*f*C-f*C*P+D*P*M*C-M*C*D*P+D*M*C*P-P*M*C*D
    assert source.T==-source
    A=(P*C-C*P)*C.inv()
    V=-P*f+D*P*M+D*M*(P-A)
    assert V*C-C*V.T==source
    nsite+=1
    # Check literal chronological marked cut products separately.
    K=S.kronecker_product(2*I2,3*I2,I2)
    assert (-K*D)*(-P)*M*C*K==K*D*P*M*C*K
    assert K*M*C*(D*K)*(-P)==-K*M*C*D*P*K
    assert (-K*D)*M*C*(-P*K)==K*D*M*C*P*K
    assert (-K*P)*M*C*(D*K)==-K*P*M*C*D*K
    nrational+=4
    # Relative contact ordering with disjoint operators U,V on two copies,
    # and a genuinely coupled C via nonproduct diagonal on gauge bases.
    E=S.Matrix([[0,-1],[1,0]])
    U=S.kronecker_product(E,I2,I2);W=S.kronecker_product(I2,E,I2)
    # Pick a nonfactorized triangular J.
    J=S.eye(8);J[0,7]=S.Rational(it+1,17);J[3,4]=S.Rational(1,5)
    a=J.inv()*U*J;b=J.inv()*W*J
    hU=a*a.T;hW=b*b.T
    lit=a*b*b.T*a.T
    assert hU*hW-lit==a*(a.T*b-b*a.T)*b.T
    ncontact+=1
print(f"PASS {ncentral} central-edge cancellation/tangent tests, {nforce} raw independent temporal derivatives, {nsite} full skew/rational source identities, {nrational} chronological two-cut placements, {ncontact} exact relative contact defects")
