#!/usr/bin/env python3
"""Exact signed-source algebra, two-root inverse placements and reciprocal jets."""
from collections import Counter
from itertools import combinations, product
from random import Random
import sympy as s
from sympy import Rational as Q

cts=Counter()
def check(label,b):
    assert b,label
    cts[label]+=1

def mul2(A,B):
    a,b,c,d=A;e,f,g,h=B
    return (a*e,b*e+a*f,c*e+a*g,d*e+b*g+c*f+a*h)
def add2(A,B):return tuple(a+b for a,b in zip(A,B,strict=True))
def sc2(k,A):return tuple(k*a for a in A)
rng=Random(180291)
for k in range(120):
    pts=[]
    for i in range(5+k%5):
        P=Q(rng.randint(-5,8),1+rng.randint(0,3))
        F,G,D,Y1,Y2=[Q(rng.randint(-9,9),1+rng.randint(0,4)) for _ in range(5)]
        pts.append((P,F,G,D,Y1,Y2))
    Z0=sum(x[0] for x in pts)
    if Z0==0:continue
    Z=N=(0,0,0,0)
    for P,F,G,D,Y1,Y2 in pts:
        T=(1,F,G,F*G)
        Z=add2(Z,sc2(P,T))
        N=add2(N,sc2(-P,mul2(T,(D,Y1,Y2,0))))
    unit=(1,0,0,0)
    delta=add2(sc2(1/Z0,Z),(-1,0,0,0))
    inv=sc2(1/Z0,add2(add2(unit,sc2(-1,delta)),mul2(delta,delta)))
    actual=mul2(N,inv)[3]
    E=lambda f:sum(q[0]*f(q) for q in pts)/Z0
    fs,gs,ds=E(lambda q:q[1]),E(lambda q:q[2]),E(lambda q:q[3])
    expected=-E(lambda q:(q[1]-fs)*(q[2]-gs)*(q[3]-ds)
                  +q[4]*(q[2]-gs)+q[5]*(q[1]-fs))
    check('exact original signed mixed source quotient',actual==expected)
    test=E(lambda q:-q[3]*((q[1]-fs)*(q[2]-gs)-E(lambda p:(p[1]-fs)*(p[2]-gs))))
    check('exact literal centered product minus covariance',test==actual+E(lambda q:q[4]*(q[2]-gs)+q[5]*(q[1]-fs)))

x,y=s.symbols('x y')
def X(f):return x*s.diff(f,x)
def Y(f):return y*s.diff(f,y)
def ct(f):return s.expand(f).coeff(x,0).coeff(y,0)
for n in range(1,5):
    W=9+x+1/x+y+1/y+x/y+y/x
    P=Q(n,3)+Q(2,7)*(x+1/x)-(y**n+y**(-n))
    A=(x+x**(-1))*(y+1/y)+Q(n,2)*(x*y+1/(x*y))
    Gamma=Q(3,7)*(x/y+y/x)+Q(5,9)*(y+1/y)
    S=Y(P)-P*Gamma
    check('exact reversed double IBP with signed scalar',ct(W*A*X(S))==ct(P*(Y(X(W*A))+Gamma*X(W*A))))

def adj(q):
    a,b,c,d=q
    return s.Matrix([[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],
      [2*(c*b+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],
      [2*(d*b-a*c),2*(d*c+a*b),a*a-b*b-c*c+d*d]])
def cross(a):
    b,c,d=a
    return s.Matrix([[0,-d,c],[d,0,-b],[-c,b,0]])
def PSD3(M):
    return all(M.extract(i,i).det()>=0 for p in (1,2,3)
               for i in combinations(range(3),p))
QTS=[(Q(1),0,0,0),(Q(3,5),Q(4,5),0,0),
     (Q(5,13),0,Q(12,13),0),(Q(15,17),0,0,Q(8,17))]
axes=[(1,0,0),(0,1,0),(0,0,1)]
for N,rho in [(3,Q(2,7)),(4,Q(3,11))]:
    T=s.zeros(3*N); S=s.zeros(N)
    V=[]
    for e in range(N):
        j=(e+1)%N; L=adj(QTS[(e+N)%len(QTS)]); V.append(L)
        T[3*e:3*e+3,3*j:3*j+3]=L
        S[e,j]=1
    H=(2+rho)*s.eye(3*N)-T-T.T; R=H.inv()
    G=((2+rho)*s.eye(N)-S-S.T).inv()
    dH={}; dR={}
    def blocks(e,A):
        n=(e+1)%N
        Z=s.zeros(3*N)
        Z[3*e:3*e+3,3*n:3*n+3]=A
        return -(Z+Z.T)
    for e,a in product(range(N),range(3)):
        dH[e,a]=blocks(e,cross(axes[a])*V[e])
        dR[e,a]=-R*dH[e,a]*R
    def bridge(e,j):
        A=[e,(e+1)%N];B=[j,(j+1)%N]
        return sum(G[e,A[p]]*G[A[1-p],B[q]]*G[B[1-q],j] for p,q in product((0,1),repeat=2))
    for e,j,a,b in product(range(N),range(N),range(3),range(3)):
        E=dH[e,a]; J=dH[j,b]
        M=blocks(e,cross(axes[a])*cross(axes[b])*V[e]) if e==j else s.zeros(3*N)
        D=R*J*R*E*R+R*E*R*J*R-R*M*R
        check('actual covariant inverse two-link derivative identity',H*D+J*dR[e,a]+E*dR[j,b]+M*R==s.zeros(3*N))
        Y0=D[3*e:3*e+3,3*j:3*j+3]
        cap=bridge(e,j)+sum(G[e,p]*G[q,r]*G[t,j]
                  for p,q in [(j,(j+1)%N),((j+1)%N,j)]
                  for r,t in [(e,(e+1)%N),((e+1)%N,e)])
        if e==j:
            cap+=G[e,e]*G[(e+1)%N,j]+G[e,(e+1)%N]*G[e,j]
        check('actual two-ended bridge domination', PSD3(cap*cap*s.eye(3)-Y0.T*Y0))

for m,v in product([-3,0,2],[Q(1,7),Q(2,11),Q(5,13)]):
    H=s.Matrix([[m,1,0],[1,0,2],[0,2,-m]])
    J=s.diag(0,0,1)
    K=s.diag(1,0,0)
    U=(H*H+v*v*s.eye(3)).inv()
    a=J*U-H*U*(J*H+H*J)*U
    Rp=(H-s.I*v*s.eye(3)).inv()
    Rm=(H+s.I*v*s.eye(3)).inv()
    b=-(Rp*J*Rp+Rm*J*Rm)/2
    check('exact two-root reciprocal derivative',all(s.simplify(x)==0 for x in a-b))
    check('exact separated source trace',s.simplify(s.trace(K*a)-s.trace(K*b))==0)

for label,n in cts.items():print(f'{label}: {n}')
