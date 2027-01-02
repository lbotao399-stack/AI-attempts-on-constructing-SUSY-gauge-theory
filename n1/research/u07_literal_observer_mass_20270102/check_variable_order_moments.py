#!/usr/bin/env python3
"""Exact rational diagnostics of the variable-order LET geometry.

Finite path roster only. No measure of physical links or RG fit.
The four-axis moment formulas follow from independent row digits
and exact reverse-tail column enumeration, not from numerical fits.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

def distribution(L,m):
    c=Counter({0:1})
    for _ in range(m):
        nxt=Counter()
        for t,w in c.items():
            for d in range(-(L-1)//2,(L-1)//2+1):
                nxt[t+d]+=w
        c=nxt
    assert sum(c.values())==L**m
    assert sum(d*w for d,w in c.items())==0
    assert F(sum(d*d*w for d,w in c.items()),L**m)==F(m*(L*L-1),12)
    return c

def lengths(Ls):
    R=[1]*(len(Ls)+1)
    for i in range(len(Ls)-1,-1,-1):
        R[i]=Ls[i]*R[i+1]
    return R

def abstract_check(Ls,ms):
    R=lengths(Ls)
    m0=ms[0]; RR=R[0]
    s1=sum(m*(u-v) for m,u,v in zip(ms,R,R[1:]))
    s2=sum(m*(u*u-v*v) for m,u,v in zip(ms,R,R[1:]))
    assert s1==m0*RR + sum((ms[i+1]-ms[i])*R[i+1] for i in range(len(ms)-1))-ms[-1]
    assert s2==m0*RR*RR + sum((ms[i+1]-ms[i])*R[i+1]**2 for i in range(len(ms)-1))-ms[-1]
    assert 2*s1<=(2*m0+1)*RR
    assert 8*s2<=(8*m0+1)*RR*RR

def squaresafe(A,B,C):
    """A <= (sqrt(B)+sqrt(C))², exactly over nonnegative rationals."""
    return A<=B+C or (A-B-C)**2<=4*B*C

def exact_two_step(n,Ls,ms):
    R=lengths(Ls); RR=R[0]
    row_dist=[distribution(L,m) for L,m in zip(Ls,ms)]
    row_den=1
    for L,m in zip(Ls,ms): row_den*=L**m
    row_d2=row_l2=0
    for (u,wu),(v,wv) in product(*[list(c.items()) for c in row_dist]):
        w=wu*wv
        row_d2+=(R[1]*u+v)**2*w
        row_l2+=(R[1]*abs(u)+abs(v))**2*w
    assert F(row_d2,row_den)==F(sum(m*(a*a-b*b) for m,a,b in zip(ms,R,R[1:])),12)
    # Four-axis squared length ≤ 16 times one-axis squared length.
    assert F(16*row_l2,row_den)<=F(8,3)*(ms[0]+F(1,2))*RR**2

    tails=[distribution(L,m-1) for L,m in zip(Ls,ms)]
    den=1
    for L,m in zip(Ls,ms): den*=L**(m-1)
    count=0
    for z in range(n*RR):
        tmean=td2=pd2=dl2=dd2=0
        for (u,wu),(v,wv) in product(*[list(c.items()) for c in tails]):
            w=wu*wv
            # Exact inverse of centered primary box from fine to coarse.
            a=z
            dys=[]
            for j,T in ((1,v),(0,u)):
                L=Ls[j]; M=n
                for k in range(j): M*=Ls[k]
                a0=(a-T+(L-1)//2)%(L*M)
                a,d=divmod(a0,L)
                dys.append(d-(L-1)//2)
            d0,d1=dys[::-1]
            assert 0<=a<n
            T=R[1]*u+v; P=R[1]*d0+d1
            assert abs(2*P)<=RR-1
            assert (RR*a+T+P)%(n*RR)==z
            tmean+=T*w; td2+=T*T*w; pd2+=P*P*w
            dd2+=(T+P)**2*w
            dl2+=(R[1]*abs(u+d0)+abs(v+d1))**2*w
        assert tmean==0
        exact_tail=F(sum((m-1)*(a*a-b*b) for m,a,b in zip(ms,R,R[1:])),12)
        assert F(td2,den)==exact_tail
        assert squaresafe(F(dd2,den),F((RR-1)**2,4),F(RR**2,12)*(ms[0]-1+F(1,8)))
        assert squaresafe(F(16*dl2,den),4*(RR-1)**2,F(8,3)*(ms[0]-1+F(1,2))*RR**2)
        count+=1
    return count

def main():
    rng=Random(70102)
    for _ in range(350):
        k=rng.randrange(1,40); Ls=[3**rng.randrange(1,5) for _ in range(k)]
        ms=[rng.randrange(5,30)]
        for s in range(1,k): ms.append(ms[-1]+rng.randrange(2))
        abstract_check(Ls,ms)
    c=0
    for n,Ls,ms in ((2,[3,3],[5,6]),(2,[3,9],[5,5]),(1,[9,3],[6,7])):
        c+=exact_two_step(n,Ls,ms)
    print("PASS 350 exact variable-ratio/order Abel checks (depth ≤39)")
    print(f"PASS {c} fixed-endpoint reverse-tail column checks, exact rational moments")
    print("PASS 3 exact row and column lifted-length bounds; finite roster only")

if __name__=="__main__":
    main()
