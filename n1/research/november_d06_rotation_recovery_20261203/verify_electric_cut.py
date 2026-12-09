#!/usr/bin/env python3
"""Finite exact fixtures, not infinite-volume or path-integral certification.
D06 R98 original electric-spin truncations. Run: python3 -I -B verify_electric_cut.py.
Pure stdlib, rational arithmetic including every group-average fixture.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod
from random import Random

def character(n, tr):
    """Spin n/2 character on SL2 at fundamental trace tr."""
    a,b=Q(0),Q(1)
    for _ in range(n):
        a,b=b,tr*b-a
    return b

def schur(n,t,v,y):
    """Conjugation Haar average over z uniform on [-1,1].
    Fundamental trace is a+b*i*z. Store powers in the formal variable i*z."""
    a,b=(y+1/y)*t,(y-1/y)*v
    prev,cur=[],[Q(1)]
    for _ in range(n):
        nxt=[Q(0)]*(len(cur)+1)
        for j,x in enumerate(cur):
            nxt[j]+=a*x
            nxt[j+1]+=b*x
        for j,x in enumerate(prev):
            nxt[j]-=x
        prev,cur=cur,nxt
    return sum((x*(-1)**(j//2)/Q(j+1) for j,x in enumerate(cur) if j%2==0),Q(0))

def irrep_and_moments():
    nm=0
    for n in range(81):
        # n=2j; doubled weights n-2k.
        assert sum((Q(n-2*k,2)**2 for k in range(n+1)),Q())*12 == (n+1)*n*(n+2)
        assert sum(n>=4*k for k in range(n+1))*4>=n+1
        for y in map(Q,("1","5/4","3/2","2")):  # y=exp(s/4); all powers integral
            w=[y**(2*(n-2*k)) for k in range(n+1)]
            assert sum(w)==character(n,y*y+1/(y*y))
            assert 4*sum(w)>=(n+1)*y**n   # exp(sj/2)
            nm+=1
    ns=0
    for y in map(Q,("1","6/5","2","7/3")): # y=exp(s/2)
        for u in map(Q,("0","1/4","3/4","1","4","-3")):
            t,v=(1-u*u)/(1+u*u),2*u/(1+u*u)
            for n in range(21):
                assert schur(n,t,v,y)==character(n,y+1/y)*character(n,2*t)/(n+1)
                ns+=1
    nt=0
    # Decompose (1+chi_(1/2)/2)^n and its Taylor partial sums.
    c=[Q(1)]; beta=Q(7,3); acc=[]
    for n in range(29):
        assert len(c)==n+1 and all(x>0 for x in c)
        acc+=[Q(0)]
        for j,x in enumerate(c):
            old=acc[j]
            acc[j]+=beta**n*x/factorial(n)
            assert acc[j]>=old
        assert sum((j+1)*v for j,v in enumerate(c))==2**n
        for t in map(Q,("-1","-3/5","0","1/3","1")):
            assert sum(x*character(j,2*t) for j,x in enumerate(c))==(1+t)**n
            assert sum(x*character(j,2*t) for j,x in enumerate(acc)) == sum(
                (beta*(1+t))**k/factorial(k) for k in range(n+1))
            nt+=1
        out=c+[Q(0)]
        for j,x in enumerate(c):
            out[j+1]+=x/2
            if j: out[j-1]+=x/2
        c=out
    return nm,ns,nt

def mul(A,B):
    Bt=list(zip(*B))
    return [[sum((x*y for x,y in zip(row,col)),Q()) for col in Bt] for row in A]
def sub(A,B):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
def ee(n): return [[Q(i==j) for j in range(n)] for i in range(n)]

def near_window():
    rng=Random(98261); nw=0; nons=0
    for n in range(2,8):
        ident=ee(n)
        for trial in range(6):
            # Noncommuting, nondiagonal electric projection; distinct thermal weights.
            v=[Q(rng.randrange(1,5)) for _ in range(n)]; d=sum(x*x for x in v)
            U=[[ident[i][j]-2*v[i]*v[j]/d for j in range(n)] for i in range(n)]
            r=1+trial%(n-1)
            P=[[sum(U[i][a]*U[j][a] for a in range(r)) for j in range(n)] for i in range(n)]
            V=sub(ident,P)
            assert mul(P,P)==P and all(0<=V[i][i]<=1 for i in range(n))
            if any(P[i][j] for i in range(n) for j in range(i)): nons+=1
            p=[Q(2+i,n+5)**(1+n//2) for i in range(n)]; z=sum(p);p=[x/z for x in p]
            eps=sum(p[i]*V[i][i] for i in range(n))
            A=[[Q(rng.randrange(-5,6),1+i+j) for j in range(n)] for i in range(n)]
            PA=mul(P,A); pap=mul(PA,P); u=mul(V,A); v=mul(PA,V)
            K=sum(x*x for row in A for x in row)  # HS^2 bounds op^2
            for j in range(n):
                assert sum(x*x for x in u[j]) <= K*V[j][j]
                assert sum(v[i][j]**2 for i in range(n)) <= K*V[j][j]
            for L in map(Q,("1/2","1","3/2","4")):
                for sel in range(3):
                    W=[(j,i) for j,i in product(range(n),repeat=2)
                       if p[i]<=L*p[j] and (sel==0 or (i+j+trial)%3!=sel)]
                    err=sum(p[i]*(A[j][i]-pap[j][i])**2 for j,i in W)
                    assert all(A[j][i]-pap[j][i]==u[j][i]+v[j][i] for j,i in W)
                    assert err<=2*(1+L)*K*eps
                    a=sum(p[i]*A[j][i]**2 for j,i in W)
                    b=sum(p[i]*pap[j][i]**2 for j,i in W)
                    assert 0<=a<=K and 0<=b<=K and (a-b)**2<=4*K*err
                    nw+=1
    assert nons>0
    return nw,nons

def signed_ratios():
    rng=Random(987);cnt=0
    for d in range(1,8):
        for trial in range(9):
            r=[Q(rng.randrange(15,21),20) for _ in range(d)]
            assert 0<=1-prod(r)<=sum(1-x for x in r)
            # Integrate against signed probability, not pointwise positivity.
            x=[Q(-1,100),Q(23,100),Q(78,100)]
            rr=[prod(r),r[0],Q(1)]; f=[Q(2+trial,3),Q(-5,7),Q(-1,4)]
            E=lambda g: sum(a*b for a,b in zip(x,g))
            TV=sum(map(abs,x)); D=max(1-k for k in rr); M=max(map(abs,f))
            z=E(rr); assert z>0
            nf=E([a*b for a,b in zip(rr,f)])
            assert abs(nf-E(f))<=TV*D*M and abs(z-1)<=TV*D
            assert (nf/z-E(f))*z==(nf-E(f))-E(f)*(z-1)
            assert abs(nf/z-E(f))<=TV*D*(M+abs(E(f)))/z
            cnt+=1
    return cnt

if __name__=='__main__':
    a,b,c=irrep_and_moments();d,e=near_window();f=signed_ratios()
    print(f'PASS exact: {a} spin moment/quarter bounds; {b} explicit SU(2) central character averages; '
          f'{c} positive-character Taylor evaluations; {d} weighted transition windows '
          f'({e} noncommuting projection fixtures); {f} signed ratio and product deficits.')
