#!/usr/bin/env python3
"""Independent Gaussian Berezin/determinant Ward test, exact in a prime field.
A two-component finite Dirac toy for signs, centered contacts and AP seams;
not a proof for the full compact Wilson law or its continuum.
"""
from pathlib import Path
from hashlib import sha1
from random import Random
from math import comb
from fractions import Fraction as Q
import sys

root=Path(sys.argv[1])
pins={'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
      'native_stress_candidate111.md':'4bdf72ddcc85b10cab6873270fa63bec573754a5',
      'near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd',
      'actual_variance_endpoint.md':'fe2de8ad9142b770af4af3c92f6054351554e8e0',
      'native_angular_deformation.md':'f38e7df6f5869f622a0190f06e64ad4963336f31'}
for name,s in pins.items():
    b=(root/name).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==s
p=65537
def mod(q):
    q=Q(q);return q.numerator*pow(q.denominator,-1,p)%p
I2=mod(Q(1,2))
def det(A):
    T=[r[:] for r in A];v=1
    for i in range(len(T)):
        piv=next((k for k in range(i,len(T)) if T[k][i]%p),None)
        if piv is None: return 0
        if piv!=i: T[i],T[piv]=T[piv],T[i];v=-v
        w=T[i][i]%p;v=v*w%p;winv=pow(w,-1,p)
        for j in range(i+1,len(T)):
            c=T[j][i]*winv%p
            if c:T[j][i:]=[(a-c*b)%p for a,b in zip(T[j][i:],T[i][i:])]
    return v%p
def submatrix(A,rr,cc):
    return [[v for j,v in enumerate(row) if j not in cc] for i,row in enumerate(A) if i not in rr]
def d_minor(D,L,omit):
    A=submatrix(D,omit,omit);B=submatrix(L,omit,omit)
    return sum(det(A[:i]+[row]+A[i+1:]) for i,row in enumerate(B))%p
def mm(A,B):return [[sum(a*b for a,b in zip(x,y))%p for y in zip(*B)] for x in A]
def msub(A,B):return [[(a-b)%p for a,b in zip(x,y)] for x,y in zip(A,B)]
rng=Random(722151)
tested=nonzero=0
for trial in range(5):
    X,Y=4,4;n=X*Y;S=range(n)
    def go(x,nu,j):return ((x%X+j)%X)+(x//X)*X if nu==0 else x%X+((x//X+j)%Y)*X
    # Random symmetric, compact nearest-neighbor hopping with BOTH antiperiodic seams.
    # Connection signs and scalar hopping coefficients can be inhomogeneous.
    D=[[0]*n for _ in S]; A=[[0]*n for _ in S]; U=[[0]*n for _ in range(2)]
    g=[0,1,0,-1]
    def vel(x,nu):return -g[x//X] if nu==0 else g[x%X]
    for x in S:
        D[x][x]=13+rng.randrange(4)
        for nu in (0,1):
            y=go(x,nu,1);u=rng.choice([-1,1])*(-1 if (x%X==X-1 if nu==0 else x//X==Y-1) else 1)
            U[nu][x]=u;D[x][y]=D[y][x]=u*(1+rng.randrange(3))
            A[x][y]=vel(x,nu)*u*I2%p;A[y][x]=-A[x][y]%p
    den=det(D);assert den
    iden=pow(den,-1,p)
    # C_h=Cov(M_h,M0)=-G(0,h)^2 including coincident contact
    G=[(-1)**x*det(submatrix(D,{x},{0}))*iden%p for x in S]
    assert all(sum(D[x][y]*G[y] for y in S)%p==(x==0) for x in S)
    c=-G[0]%p; C=[-v*v%p for v in G]
    L=msub(mm(D,A),mm(A,D))
    assert d_minor(D,L,set())==0
    assert all(A[x][0]==A[0][x]==0 for x in S)
    for x in range(1,n):
        # Source J, two physical action marks, built via independent determinant
        # principal minors. The sign of odd-order action insertions is negative.
        JMM=(-d_minor(D,L,{x,0})-c*(d_minor(D,L,{x})+d_minor(D,L,{0})))*iden%p
        dv=[Q(-1,60),Q(3,20),Q(-3,4),Q(0),Q(3,4),Q(-3,20),Q(1,60)]
        Pm=[Q(1,30),Q(-3,10),Q(8,15),Q(-3,10),Q(1,30)]
        def bond(y,nu):return -G[y]*U[nu][y]*G[go(y,nu,1)]%p
        def Gibbs(y,nu):
            def pm(i):return sum(mod(s)*C[go(i,nu,j)] for j,s in zip(range(-2,3),Pm))
            y1=go(y,nu,1)
            return (I2*(C[y]+C[y1]+pm(y)+pm(y1))-bond(y,nu))%p
        flux=sum(vel(x,nu)*(bond(x,nu)-bond(go(x,nu,-1),nu)) for nu in (0,1))%p
        assert JMM==flux,(trial,x,JMM,flux)
        deriv=sum(vel(x,nu)*sum(mod(a)*C[go(x,nu,j)] for j,a in zip(range(-3,4),dv)) for nu in (0,1))%p
        corr=sum(vel(x,nu)*(Gibbs(x,nu)-Gibbs(go(x,nu,-1),nu)) for nu in (0,1))
        assert deriv==(JMM+corr)%p
        tested+=2;nonzero+=(JMM!=0)
assert nonzero>15
# Independent circle interpolation weights from Lagrange cardinal evaluations
# at 0 on nodes n^2: n*c_n are the unique weights that match all first k odd
# derivative conditions. Derive without Laurent-polynomial or binomial recurrences.
nchecks=0
for k in range(1,25):
    weights=[]
    for n in range(1,k+1):
        w=Q(1)
        for m in range(1,k+1):
            if m!=n:w*=Q(-m*m,n*n-m*m)
        weights.append(w)
        assert w==Q(2*(-1)**(n+1)*comb(2*k,k-n),comb(2*k,k))
        nchecks+=1
    assert sum(weights)==1
    assert sum(w*n**(2*k) for n,w in enumerate(weights,1))!=0
assert (-2)*(Q(1,2)-1)-4*Q(1,2)==-1  # a=P/N, P~sqrt N
print(f'PASS: {len(pins)} source pins; {tested} AP finite Gaussian signed determinant global Ward/bond identities ({nonzero} nonzero signed three-point readings); {nchecks} independent cardinal moment weights.')
