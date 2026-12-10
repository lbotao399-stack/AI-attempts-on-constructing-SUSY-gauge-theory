#!/usr/bin/env python3
"""Exact checks of the cut, pair arcs, relative f-sum and true coincident source."""
import sympy as s
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
rng=Random(114)
I=s.I
# Exact rational complex paired clock read, including static and null endpoints.
pairs=0
for N in (4,8,12):
    for nu in (I,-I,-s.Integer(1)):
        cos=s.re(nu); sin=s.im(nu); z=2-2*cos
        for q in [s.Integer(0), s.Integer(1)]+[s.Rational(j,k) for k in range(2,8) for j in range(1,k)]:
            d=(1-q)**2+q*z
            for h,k in [(2,3),(-1,2),(0,-2),(5,0)]:
                a=h+I*k
                direct=sum(nu**(-t)*(q**t*a+q**(N-t)*s.conjugate(a)) for t in range(N))
                ans=(1-q**N)*(h*(1-q*q)/d+2*q*sin*k/d+I*k)
                assert s.expand(direct-ans)==0
                assert s.cancel(2*q*sin/d-2*sin/z+2*sin*(1-q)**2/(z*d))==0
                rem=2*abs(sin)*(1-q)**2/(z*d)
                d0=min(s.Rational(1,4),z/2)
                assert (1-q**N)*rem <= (4/(z*d0))*(1-q)*(1-q**(N-1))
                pairs+=1

def car(n,k):
    M=s.zeros(2**n)
    for i in range(2**n):
        if (i>>k)&1:
            j=i^(1<<k)
            M[j,i]=(-1)**((i&((1<<k)-1)).bit_count())
    return M

def gamma(M):
    n=M.rows
    subsets=[[k for k in range(n) if i>>k&1] for i in range(2**n)]
    out=s.zeros(2**n)
    for i,js in enumerate(subsets):
        for j,ks in enumerate(subsets):
            if len(js)==len(ks):
                out[i,j]=M.extract(js,ks).det() if js else 1
    return out

n=4;c=[car(n,i) for i in range(n)];E=s.eye(2**n)
t=s.Symbol('t')
H=s.Matrix([[2,1,0,0],[1,-1,0,0],[0,0,3,2],[0,0,2,1]])
number=sum((H[i,j]*c[i].T*c[j] for i in range(n) for j in range(n)),s.zeros(2**n))
GH=gamma(s.eye(n)+t*H)
assert GH.diff(t).subs(t,0)==number
assert GH.diff(t,2).subs(t,0)==number**2-sum(((H*H)[i,j]*c[i].T*c[j] for i in range(n) for j in range(n)),s.zeros(2**n))
HA=H.copy();HA[2:4,2:4]=s.zeros(2)
HB=H-HA
v=s.Symbol('v')
NA=sum((HA[i,j]*c[i].T*c[j] for i in range(n) for j in range(n)),s.zeros(2**n))
NB=number-NA
assert gamma(s.eye(n)+t*HA+v*HB).diff(t,v).subs({t:0,v:0})==NA*NB
assert NA*NB==NB*NA

# Concrete full Fock, positive Cholesky with noncommuting annihilator pair.
def comm(a,b):return a*b-b*a
def tr(a):return s.trace(a)
cr=[x.T for x in c]
count=shifts=contacts=0
for trial in range(6):
    P=c[0]*c[1]+s.Rational(trial+1,5)*c[2]*c[3]
    L=E+P+P*P/2
    assert P**3==s.zeros(2**n)
    Q0=s.eye(n)
    Q0[0,2]=s.Rational(1,trial+3);Q0[2,0]=Q0[0,2]
    Q0[1,3]=-s.Rational(1,trial+4);Q0[3,1]=Q0[1,3]
    J=L*gamma(Q0)
    X=J*J.T
    Y=J.T;T=Y*Y.T
    A=c[0]*c[1]+s.Rational(trial+1,7)*c[2]*c[3]
    B=A.T
    assert comm(c[0]*c[1],c[2]*c[3])==s.zeros(2**n)
    f=number+A+B
    rel=J.inv()*f*J
    sym=(rel+rel.T)/2;skew=(rel-rel.T)/2
    R=J.inv()*comm(f,comm(f,X))*J.T.inv()
    assert R==4*skew*skew+2*comm(sym,skew)
    N=4
    Z=tr(X**N)
    assert Z>0
    assert tr(X**(N-1)*comm(f,comm(f,X)))==tr(T**N*R)
    assert tr(T**N*skew*skew)<=0
    S=A*X+X*B
    S2=A*A*X+X*B*B+2*A*X*B
    assert S2!=S*S # contact is not the naive square
    def cov(a,b,t):
        t=t%N
        return tr(X**(N-t)*a*X**t*b)
    vals=[]
    for t in range(N):
        if t==0:
            actual=tr(X**(N-1)*S2)
        else:
            actual=tr(X**(N-t-1)*S*X**(t-1)*S)
        expected=cov(A,A,t)+cov(B,B,t)+cov(A,B,t+1)+cov(B,A,t-1)
        if t==N-1:
            correction=tr(X**N*comm(B,A))
            assert correction!=0
            assert actual!=expected
            expected+=correction
        assert actual==expected
        vals.append(actual)
        shifts+=1
    for nu in (I,-I,-s.Integer(1)):
        dft=lambda f,g:sum(nu**(-t)*cov(f,g,t) for t in range(N))
        # use unphased form; equivalent to the two Hermitian half-phase factors
        assert s.expand(sum(nu**(-t)*vals[t] for t in range(N))-dft(A+B/nu,A+nu*B)-nu*tr(X**N*comm(B,A)))==0
        contacts+=1
    count+=1
print(f"PASS: {pairs} exact mixed clock-pair bounds incl null/static; 3 exterior cut jets; {count} noncommuting Fock Cholesky f-sum; {shifts} literal coincident/separated source shifts and {contacts} Fourier phase checks")
