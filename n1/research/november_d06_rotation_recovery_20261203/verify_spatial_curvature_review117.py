#!/usr/bin/env python3
"""Independent finite rational check of spatial curvature force and mixed contacts."""
from fractions import Fraction as R
from random import Random
import sympy as S
rng=Random(117081)
O=(R(0),)*4;I=(R(1),R(0),R(0),R(0))
def add(*a):return tuple(sum(z) for z in zip(*a))
def neg(a):return tuple(-x for x in a)
def mul(a,b):
    w,x,y,z=a;v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q+y*v+z*p-x*r,w*r+z*v+x*q-y*p)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def tangent(a):
    return tuple(R(j==a+1,2) for j in range(4))
def dualmul(a,b):
    return mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1]))
def dualinv(a):return inv(a[0]),inv(a[1])
def chain(*a):
    n=(I,O)
    for x in a:n=dualmul(n,x)
    return n
def unit():
    v=[rng.randrange(-3,4) for _ in range(3)];d=1+sum(x*x for x in v)
    return (R(2-d,d),*(R(2*x,d) for x in v))
def shift(x,d,sgn=1):return tuple((a+(sgn if i==d else 0))%4 for i,a in enumerate(x))
from itertools import product
sites=list(product(range(4),repeat=3))
Ndiv=Nclock=0
for it in range(16):
    U={(x,d):unit() for x in sites for d in range(3)}
    x=(1,1,1)
    for s,j in [(0,1),(1,2),(2,0),(1,0)]:
        e=(x,s);y=shift(x,s)
        def get(w,d,a):
            q=U[w,d]
            return q,mul(tangent(a),q) if (w,d)==e else O
        def loop(w,seq,a):
            out=(I,O)
            for d,sgn in seq:
                if sgn>0:
                    out=dualmul(out,get(w,d,a));w=shift(w,d)
                else:
                    w=shift(w,d,-1);out=dualmul(out,dualinv(get(w,d,a)))
            return out
        def clover(w,a):
            arr=[(j,1),(s,1),(j,-1),(s,-1)]
            # rotate the four nonbacktracking clover faces, all based at w
            ps=[loop(w,arr[k:]+arr[:k],a) for k in range(4)]
            return (tuple(sum(q[0][n]-inv(q[0])[n] for q in ps)/8 for n in range(4)),
                    tuple(sum(q[1][n]-inv(q[1])[n] for q in ps)/8 for n in range(4)))
        div=R(0)
        for a in range(3):
            f=clover(x,a);h=clover(y,a);u=get(x,s,a)
            Ad=chain(u,h,dualinv(u))
            div+=2*(f[1][a+1]-Ad[1][a+1])
        assert div==0
        Ndiv+=1
        # Native time gauge: vary the current spatial link in two adjacent
        # time plaquettes, actual lower and upper derivatives.
        g=unit();h=U[e];k=unit()
        for a in range(3):
            hd=(h,mul(tangent(a),h))
            lo=chain(hd,(inv(g),O))
            up=chain((k,O),dualinv(hd))
            assert lo[1][0]==mul(tangent(a),mul(h,inv(g)))[0]
            assert up[1][0]==-mul(mul(k,inv(h)),tangent(a))[0]
            # Same cut with both arguments moved by one left rotation:
            # traces invariant, so upper earlier derivative equals minus later.
            assert up[1][0]==-mul(tangent(a),mul(k,inv(h)))[0]
            Nclock+=1
# Exact finite matrix check of chronological placement signs. The multiplication
# matrices M commute C as pointwise real gauge weights. Disjoint anchor
# supports, possibly entangled positive site density.
I2=S.eye(2);I4=S.eye(4);I8=S.eye(8);Z=S.zeros(8)
def kr(a,b,c):return S.kronecker_product(a,b,c)
D1=kr(S.Matrix([[0,-1],[1,0]]),I2,I2)
D2=kr(I2,S.Matrix([[0,-1],[1,0]]),I2)
M1=kr(S.diag(2,1),I2,I2);M2=kr(I2,S.diag(-1,2),I2)
g1=kr(S.diag(3,2),I2,I2);g2=kr(I2,S.diag(1,-2),I2)
K=kr(I2,I2,S.Matrix([[2,1],[1,3]]))
def comm(a,b):return a*b-b*a
def eq(a,b):assert (a-b).applyfunc(S.simplify)==S.zeros(a.rows,a.cols)
# Third factor is disjoint Fock spectator, noncommuting C gauge blocks.
L=kr(I2,I2,S.Matrix([[1,2],[0,1]]));Rr=kr(I2,I2,S.Matrix([[2,0],[-1,1]]))
V1=(D1*M1-g1/2)/4;V2=(D2*M2-g2/2)/4
Nmap=Nmix=Nchrono=0
for i in range(1,5):
    H=[]
    for j in range(4):
        H.append(S.Matrix([[2+i+j,R((i+j)%3,4)],[R((i+j)%3,4),6-j]]))
    C=S.diag(*H);Ci=C.inv()
    Cb=S.diag(*list(reversed(H)))
    for M in (M1,M2,g1,g2):eq(comm(M,C),Z)
    eq(comm(D1,K),Z);eq(comm(D2,K),Z)
    for D,M,g,V in ((D1,M1,g1,V1),(D2,M2,g2,V2)):
        Sx=V*C+C*V.T
        lo=(-K*D)*M*C*K;up=K*M*C*D*K
        eq((-lo-up-K*g*C*K)/4,K*Sx*K)
        Nmap+=1
        Cmark=L*C+C*Rr
        literal=V*Cmark+Cmark*V.T
        eq((-(-K*D)*M*Cmark*K-K*M*Cmark*D*K-K*g*Cmark*K)/4,K*literal*K)
        # Relative ordinary product difference [a_x,h_y] as stated.
        eq(literal-Cmark*Ci*Sx,V*Cmark-Cmark*Ci*V*C)
        Nmix+=2
        # Adjacent spectator at next center, not assumed to commute K.
        nextmark=L*Cb+Cb*Rr
        raw=(-(-K*D)*M*C*K*nextmark*K-K*M*C*D*K*nextmark*K-K*g*C*K*nextmark*K)/4
        eq(raw,K*Sx*K*nextmark*K)
        Nchrono+=1
    # Four left/right placements. Even raw marks disjoint; they commute.
    eq(comm(V1,V2),Z);eq(comm(V1.T,V2.T),Z)
    X=V1*C+C*V1.T;Y=V2*C+C*V2.T
    XY=V1*V2*C+V1*C*V2.T+V2*C*V1.T+C*V2.T*V1.T
    eq(XY-X*Ci*Y,V2*C*V1.T-C*V1.T*Ci*V2*C)
    Nmix+=1
print(f"PASS {Ndiv} exact rational native spatial clover divergence controls, {Nclock} actual adjacent temporal-plaquette raw spatial derivatives, {Nmap} chronological site force placements, {Nmix} literal mixed same-site relative contact checks, {Nchrono} adjacent chronological mixed spectators")
