"""Finite exact symbolic checks, not asserted samples of an infinite Wilson limit."""
from fractions import Fraction as F
from itertools import product
from hashlib import sha1
from pathlib import Path
from math import comb
from sympy import Matrix, eye, ones, zeros, symbols, integrate, simplify, Rational
here=Path(__file__).resolve().parent; scope='n1/research/november_d06_rotation_recovery_20261203'
for name,h in {'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4','gauss_ward143.md':'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4'}.items():
    b=next(p.read_bytes() for p in [here/name,here.parent/'r143_leads'/'replay_repo'/scope/name] if p.is_file())
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
def cheb(x,n):
    if n==0: return 1
    a,b=1,x
    for _ in range(1,n): a,b=b,2*x*b-a
    return b
def psi(t,g,m): return (m+g-2*t)/(m-g)
def filt(t,g,m,n): return (cheb(psi(t,g,m),n)/cheb(psi(0,g,m),n))**2
num=0
for v in [F(1,16),F(1,7),F(1,3),F(3,4)]:
    g=v*v; m=F(1); r=(1+v)/(1-v); q=psi(0,g,m)
    for n in range(1,9):
        assert cheb(q,n)==(r**n+r**(-n))/2
        for i in range(65):
            for t,inband in [(g*F(i,64),False),(g+(1-g)*F(i,64),True)]:
                z=filt(t,g,m,n); assert 0<=z<=1
                if inband: assert z<=4*r**(-2*n)
                num+=1
# Real local link-index stencil with a zero mode, evaluated exactly rather than
# via diagonal-only fixtures. Structural guard: squaring doubles the support radius.
N=13; K=zeros(N,N)
for i in range(N-1):
    row=zeros(1,N); row[0,i],row[0,i+1]=1,-1
    K+=row.T*row
g=Rational(1,64); m=Rational(5); X=((m+g)*eye(N)-2*K)/(m-g)
def matrix_cheb(X,n):
    A,B=eye(N),X
    for _ in range(1,n): A,B=B,2*X*B-A
    return B
for n in (1,2,3,4):
    T=matrix_cheb(X,n)/cheb(psi(0,g,m),n); H=T*T
    assert H==H.T and H*ones(N,1)==ones(N,1)
    assert all(H[i,j]==0 for i in range(N) for j in range(N) if abs(i-j)>2*n)
    assert H[0,2*n]!=0
# For a family of genuinely conditional histories with upper miss probability q,
# check each subset and the all-subsets majority miss bound (no independence).
n=7; nh=0
for q in [F(1,3),F(1,17),F(1,53)]:
    masses={():F(1)}
    for i in range(n):
        nd={}
        for h,a in masses.items():
            p=q/(1+(sum(h)+2*len(h))%3)
            nd[h+(1,)]=a*p; nd[h+(0,)]=a*(1-p)
        masses=nd
    for idx in product(range(2),repeat=n):
        chosen=[i for i,x in enumerate(idx) if x]
        assert sum(v for h,v in masses.items() if all(h[i] for i in chosen))<=q**len(chosen)
        nh+=1
    majority=sum(v for h,v in masses.items() if 2*sum(h)>=n)
    k=(n+1)//2
    assert majority<=comb(n,k)*q**k<=2**n*q**k
# Layer cake for the eigenvalue variable X (power k/2 vs singular power k).
x=symbols('x',positive=True); y=Rational(1,9)
for p in (1,2,3):
    for k in (10,13,18):
        A=Rational(k,2)
        assert simplify(integrate(p*x**(-p-1)*(x/y)**A,(x,0,y))-p*y**(-p)/(A-p))==0
print(f"2 actual input hashes; {num} rational Chebyshev enclosure fixtures, 4 non-diagonal exact finite local filters with range and kernel guards, {nh} dependent subset bounds, 9 inverse-moment integrations OK")
# Actual inverse approximant is a polynomial (r(0)=1), not a nonlocal inversion;
# a finite SPD tridiagonal matrix verifies far block, dense true inverse remains.
Kp=K+eye(N)*g
X=((m+g)*eye(N)-2*Kp)/(m-g); Gp=Kp.inv()
for n in (1,2,3,4):
    rr=matrix_cheb(X,n+1)/cheb(psi(0,g,m),n+1)
    b=(eye(N)-rr)*Gp
    assert b==b.T and Kp*(Gp-b)==rr
    assert all(b[i,j]==0 for i in range(N) for j in range(N) if abs(i-j)>n)
    assert b[0,n]!=0 and Gp[0,N-1]!=0
print('4 exact inverse polynomial/locality and nonzero true long-block guards OK')
