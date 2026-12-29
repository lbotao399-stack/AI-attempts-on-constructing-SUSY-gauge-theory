#!/usr/bin/env python3
"""Exact finite #1405 degree-six checker. No actual gauge-law simulation."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial

def det(a):
    n=len(a)
    if n==0: return Q(1)
    if n==1: return a[0][0]
    return sum(((-1)**j*a[0][j]*det([r[:j]+r[j+1:] for r in a[1:]])
                for j in range(n)),Q(0))

def dotx(a,b,x):
    return sum((u*v*t for u,v,t in zip(a,b,x)),Q(0))

def centered(L,R,x):
    return det([[dotx(a,b,x) for b in R] for a in L]) if len(L)==len(R) else Q(0)

def scaled(r,t): return tuple(t*v for v in r)
def mask(r,h):
    return r if h is None else tuple(v if i//2==h else Q(0) for i,v in enumerate(r))
def sqnorm(r): return sum((v*v for v in r),Q(0))
def linesum(ext,ret,x):
    v=Q(0)
    for idx in range(1<<len(ret)):
        L,R=[],[]
        for sign,rows in list(ext)+[line for k,line in enumerate(ret) if (idx>>k)&1]:
            (L if sign==1 else R).extend(rows)
        v+=abs(centered(L,R,x))
    return v

def full_norm2(ret,x):
    return sum((centered([ret[0][1][i] for i in P],
                         [ret[1][1][j] for j in M],x)**2
                for k in range(3) for P in combinations(range(2),k)
                for M in combinations(range(2),k)),Q(0))

def gram3(marked,rest,x):
    return sum((centered([mask(marked,h),*rest],[mask(marked,h),*rest],x)
                for h in range(len(x)//2)),Q(0))

def marked_tv(L,R,x,mark_l,mark_r):
    lh=[tuple(range(len(x)//2)) if i in mark_l else (None,) for i in range(len(L))]
    rh=[tuple(range(len(x)//2)) if i in mark_r else (None,) for i in range(len(R))]
    return sum((abs(centered([mask(a,h) for a,h in zip(L,cs)],
                             [mask(b,h) for b,h in zip(R,ds)],x))
                for cs in product(*lh) for ds in product(*rh)),Q(0))

def pair_tv(L,R,x,marked):
    m=len(L)
    return sum((abs(prodq(dotx(mask(L[i],h),R[j],x)
                           for i,(j,h) in enumerate(zip(pi,hs))))
                for pi in permutations(range(m))
                for hs in product(*[tuple(range(len(x)//2)) if i in marked else (None,) for i in range(m)])),Q(0))

def prodq(it):
    p=Q(1)
    for t in it: p*=t
    return p

def sign_move(I,n):
    p=list(I)+[i for i in range(n) if i not in I]
    return (-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))

def saturated_k4(L,R,x):  # first two coordinates each sign are compulsory; last two positive
    if len(L)!=len(R) or len(L)<2: return Q(0)
    n=len(L); total=Q(0)
    for I in combinations(range(n),2):
        lp=det([list(L[i][:2]) for i in I])
        if not lp: continue
        for J in combinations(range(n),2):
            rp=det([list(R[j][:2]) for j in J])
            if not rp: continue
            a=[L[i][2:] for i in range(n) if i not in I]
            b=[R[j][2:] for j in range(n) if j not in J]
            total+=sign_move(I,n)*sign_move(J,n)*lp*rp*centered(a,b,x)
    return total

def run(s,qroot):
    q=qroot*qroot; delta=1/s
    p=scaled((Q(1),Q(0),Q(1),Q(0)),qroot)
    pp=scaled((Q(0),Q(1),Q(0),Q(1)),qroot)
    r,rr=p,pp
    f,ff=scaled(p,delta),scaled(pp,delta)
    zero=scaled(p,Q(0))
    ret=[(1,(p,pp)),(-1,(r,rr))]
    F=[(1,(f,ff))]
    e=[tuple(Q(i==j) for i in range(4)) for j in range(4)]
    micros=[(sgn,(e[j],e[j+1])) for sgn in (1,-1) for j in (0,2)]
    x=(s/q,s/q,s/(2*q),s/(2*q)); x0=(Q(0),)*4
    mass=1/s**2; A=3*s/2
    expectation=lambda h:mass*h(x)+(1-mass)*h(x0)
    assert full_norm2(ret,x)==(1+A*A)**2
    assert expectation(lambda X:linesum([],ret,X))==Q(13,4)
    assert q*sum(expectation(lambda X:linesum([a],ret,X)) for a in micros)==Q(5,2)
    assert expectation(lambda X:linesum(F,ret,X))==Q(9,4)*delta**2
    assert q*sum(expectation(lambda X:linesum(F+[a],ret,X)) for a in micros)==Q(5,4)*delta**2
    assert all(linesum(F+[a],ret,x)==0 for a in micros if a[0]==1)
    # All ordinary choices B,T,F, including zeros, repetitions, both partners.
    plus=[(row,name) for name,t in (("B",Q(1)),("T",1-delta),("F",delta)) for row in (scaled(p,t),scaled(pp,t))]
    minus=[(r,"B"),(rr,"B"),(r,"T"),(rr,"T"),(zero,"F")]
    # Any masking subset: all independent sharp bins dominate the coarser choice by triangle.
    # Full raw contacts X+1 in physical units; charge-aligned model contact identity.
    raw=tuple(v+1 for v in x); raw0=(Q(1),)*4
    count=0
    for m in (1,2):
        allmarks=set(range(m))
        upper=Q(2**(2*m)*factorial(m))* (2*s)**m *delta/s**2
        rawupper=Q(2**(2*m)*factorial(m))*delta*((2*(s+q))**m/s**2+(1-mass)*(2*q)**m)
        for P in product(plus,repeat=m):
            for M in product(minus,repeat=m):
                if not any(name=="F" for _,name in P+M): continue
                L=[v for v,_ in P]; R=[v for v,_ in M]
                tv=mass*marked_tv(L,R,x,allmarks,allmarks)
                cut=mass*pair_tv(L,R,x,allmarks)
                assert tv<=upper and cut<=upper
                # Raw contact included prior to the same independent substitutions.
                rawtv=mass*marked_tv(L,R,raw,allmarks,allmarks)+(1-mass)*marked_tv(L,R,raw0,allmarks,allmarks)
                rawcut=mass*pair_tv(L,R,raw,allmarks)+(1-mass)*pair_tv(L,R,raw0,allmarks)
                assert rawtv<=rawupper and rawcut<=rawupper
                count+=1
    # Actual six-slot determinant, independently marked first/second height.
    L=[mask(f,0),p,pp]; R=[mask(r,1),r,rr]
    mat=[[dotx(a,b,x) for b in R] for a in L]
    assert mat==[[0,delta*s,0],[s/2,A,0],[0,0,A]]
    assert abs(det(mat))*mass==Q(3,4)
    assert centered([f,p,pp],[r,r,rr],x)==0
    # Gram donor: exact squared form TV^2 <= 9 Gf Gw (no floating radicals).
    gf=gram3(f,[p,pp],x); gw=gram3(r,[r,rr],x)
    tv=marked_tv([f,p,pp],[r,r,rr],x,{0},{0})
    assert tv*tv<=9*gf*gw
    # Hadamard / Schur bound; both marked heights are below chosen low threshold.
    assert gf<=dotx(f,f,x)*centered([p,pp],[p,pp],x)
    assert gw<=dotx(r,r,x)*centered([r,rr],[r,rr],x)
    assert gf==delta**2*gw and gw>0
    # Kernel4 stratum: H both kernel and positive, kappa includes H kernel determinant.
    H1,H2=scaled((Q(1),0,1,0),qroot),scaled((0,Q(1),0,1),qroot)
    kappa=det([list(H1[:2]),list(H2[:2])])**2
    fk=scaled(H1,delta); wk=H1
    fk0=mask(fk,0); wkpos=mask(wk,1)
    xp=(s/q,s/q)
    assert abs(saturated_k4([fk0,H1,H2],[wkpos,H1,H2],xp))==kappa*delta*s
    assert abs(saturated_k4([mask(fk,1),H1,H2],[wkpos,H1,H2],xp))==kappa*delta*s # same-height positive pair (not offdiag)
    # One plus and one minus unit positive microscopic complete line after H top.
    E1=(Q(0),Q(0),Q(1),Q(0)); E2=(Q(0),Q(0),Q(0),Q(1))
    double=abs(saturated_k4([H1,H2,E1,E2],[H1,H2,E1,E2],xp))
    assert q*q*double==kappa*s**2
    hs2=sum(v*v for v in xp)
    assert q*q*double==kappa*q*q*hs2/2
    assert (kappa*delta*s)**2<=kappa*kappa*delta**2*sqnorm(H1)*sqnorm(wk)*hs2
    # Two distinct positive heights after compulsory kernel4; exact offdiag vanishes.
    K1=scaled((Q(1),0,1,0,1,0),qroot); K2=scaled((0,Q(1),0,1,0,1),qroot)
    x2=(s/q,s/q,s/(2*q),s/(2*q)); kf=scaled(K1,delta)
    assert saturated_k4([mask(kf,1),K1,K2],[mask(K1,2),K1,K2],x2)==0
    assert abs(saturated_k4([mask(kf,0),K1,K2],[mask(K1,2),K1,K2],x2))==kappa*delta*s/2
    return count,gf,gw

def check_gram_independent():
    # Deterministic nonparallel three-row rosters, three distinct paired heights.
    for k in range(1,9):
        X=(Q(1,k),Q(1,k),Q(2*k,3),Q(2*k,3),Q(k+3),Q(k+3))
        L=[tuple(Q(((i+1)*(j+2)+k*(i+3)+i*j*j)%11-5,k+1) for j in range(6)) for i in range(3)]
        R=[tuple(Q(((i+2)*(j+1)+k*j+i*i*j)%13-6,k+2) for j in range(6)) for i in range(3)]
        gf=gram3(L[0],L[1:],X); gw=gram3(R[0],R[1:],X)
        tv=marked_tv(L,R,X,{0},{0})
        assert tv*tv<=9*gf*gw
        assert gf<=dotx(L[0],L[0],X)*centered(L[1:],L[1:],X)
        assert gw<=dotx(R[0],R[0],X)*centered(R[1:],R[1:],X)

if __name__=="__main__":
    check_gram_independent()
    for s in map(Q,(2,5,17,101)):
        for qr in (Q(1),Q(1,7)):
            count,gf,gw=run(s,qr)
            print("s=",s,"q=",qr*qr,"degree<=4 rosters=",count,"six-slot=3/4","Gf=",gf,"Gw=",gw)
    print("EXACT FINITE CHECKS PASS")
