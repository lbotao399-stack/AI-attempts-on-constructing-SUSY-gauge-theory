#!/usr/bin/env python3
"""Exact independent finite controls for the original line contact source.
Even nilpotent M_i are represented by masks. Q is a real paired covariance
constructed from rational Ginsparg-Wilson chirality blocks; this is an algebra
check, not a sample of the actual fluctuating gauge measure.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial


def add(p, q):
    r = p.copy()
    for m,v in q.items(): r[m] = r.get(m, 0) + v
    return {m:v for m,v in r.items() if v}


def mul(p, q):
    r = {}
    for m,a in p.items():
        for n,b in q.items():
            if not m & n: r[m|n] = r.get(m|n, 0) + a*b
    return {m:v for m,v in r.items() if v}


def line_coefficient(profiles):
    k, n = len(profiles), len(profiles[0])
    tab = {0:{0:F(1)}}
    for i in range(n):
        out = {m:p.copy() for m,p in tab.items()}
        for m,p in tab.items():
            for j,f in enumerate(profiles):
                if not (m >> j)&1:
                    new = m | 1<<j
                    out[new] = add(out.get(new, {}), mul(p, {0:-f[i],1<<i:f[i]}))
        tab = out
    return tab.get((1<<k)-1,{})


def partitions(n):
    if not n:
        yield (); return
    for p in partitions(n-1):
        yield p+((n-1,),)
        for j,b in enumerate(p): yield p[:j]+(b+(n-1,),)+p[j+1:]


def prod(vals):
    x=F(1)
    for v in vals: x*=v
    return x


def partition_coefficient(profiles):
    n=len(profiles[0]); out={}
    for p in partitions(len(profiles)):
        v={0:F(1)}
        for b in p:
            fb=[prod(profiles[j][i] for j in b) for i in range(n)]
            block={1<<i:factorial(len(b))*f for i,f in enumerate(fb)}
            block[0]=-factorial(len(b)-1)*sum(fb)
            v=mul(v,block)
        out=add(out,v)
    return out


def determinant(mat):
    if not mat: return F(1)
    a=[list(row) for row in mat]; result=F(1)
    for j in range(len(a)):
        piv=next((i for i in range(j,len(a)) if a[i][j]),None)
        if piv is None: return F(0)
        if piv!=j: a[piv],a[j]=a[j],a[piv]; result=-result
        t=a[j][j]; result*=t
        for i in range(j+1,len(a)):
            f=a[i][j]/t
            for l in range(j+1,len(a)): a[i][l]-=f*a[j][l]
    return result


def expectation(poly,Q):
    return sum(c*determinant([[Q[i][j] for j in range(len(Q)) if mask>>j&1]
                              for i in range(len(Q)) if mask>>i&1]) for mask,c in poly.items())


def det_coeff(profiles,Q):
    k=len(profiles); n=len(Q); result=F(0)
    for S in combinations(range(n),k):
        D=determinant([[Q[i][j]-int(i==j) for j in S] for i in S])
        P=sum(prod(profiles[j][i] for j,i in enumerate(p)) for p in permutations(S))
        result+=D*P
    return result


def covariance(n,m):
    # D_j=(I+U_j)/2, U_j a real rotation on (+,-) paired chirality.
    # Each real line carries an identity complex spin pair.
    cvals=[F(1),F(0),F(3,5),F(-3,5),F(5,13),F(-5,13)]
    svals=[F(0),F(1),F(4,5),F(4,5),F(12,13),F(12,13)]
    eig=[]
    for c,s in zip(cvals,svals):
        assert c*c+s*s==1
        a=m+(1-m)*(1+c)/2; b=(1-m)*s/2
        eig.append(a/(a*a+b*b))
    U=[[F(int(i==j)) for j in range(n)] for i in range(n)]
    # Exact cross-site orthogonal rotations preserve paired chirality.
    for i,j in [(0,3),(1,4),(2,5),(0,1)]:
        ri,rj=U[i],U[j]
        U[i]=[F(3,5)*a+F(4,5)*b for a,b in zip(ri,rj)]
        U[j]=[-F(4,5)*a+F(3,5)*b for a,b in zip(ri,rj)]
    return [[sum(U[i][l]*eig[l]*U[j][l] for l in range(n)) for j in range(n)] for i in range(n)]


def centered(f): return {0:-sum(f),**{1<<i:v for i,v in enumerate(f)}}


n=6 # 2 sites x 3 quaternionic color lines of chosen chirality
profiles_0=[tuple(F((j+2)*(i//3+1)%7 - 3, j+1) for i in range(n)) for j in range(7)]
profiles_1=[tuple(F((j+2)*(i//3+1)%5+1, j+1) for i in range(n)) for j in range(7)]
profiles_2=[tuple(F(int(i//3==j%2)) for i in range(n)) for j in range(7)]
checks=0
for profiles in [profiles_0,profiles_1,profiles_2]:
    for k in range(1,8):
        p=profiles[:k]; direct=line_coefficient(p); part=partition_coefficient(p)
        assert direct==part, (k,direct,part)
        checks+=1
        for m in [F(1,3),F(1,7),F(0),F(1)]:
            Q=covariance(n,m)
            assert expectation(direct,Q)==det_coeff(p,Q)
            checks+=1
# A massless invertible overlap has B_0=I, including these controls.
Q=covariance(n,F(0)); f=(F(1),)*n; g=(F(1),)*3+(F(0),)*3
plain=mul(centered(f),centered(g)); corrected=line_coefficient([f,g]); overlap=sum(a*b for a,b in zip(f,g))
assert expectation(plain,Q)==-overlap==-3
assert expectation(corrected,Q)==0
for m in [F(1,3),F(1,7)]:
    Q=covariance(n,m); A=[[Q[i][j]-int(i==j) for j in range(n)] for i in range(n)]
    t=lambda profile,M:sum(v*M[i][i] for i,v in enumerate(profile))
    cross=lambda M:sum(f[i]*g[j]*M[i][j]*M[j][i] for i in range(n) for j in range(n))
    assert expectation(plain,Q)==t(f,A)*t(g,A)-cross(Q)
    assert expectation(corrected,Q)==t(f,A)*t(g,A)-cross(A)
    assert expectation(corrected,Q)-expectation(plain,Q)==overlap+2*t(tuple(a*b for a,b in zip(f,g)),A)
    checks+=3
print(f'PASS: {checks} exact rational checks through seven simultaneous labels; ordinary overlapping product = -3, original corrected product = 0 in invertible massless control')
