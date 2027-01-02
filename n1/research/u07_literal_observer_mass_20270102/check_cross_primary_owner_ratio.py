#!/usr/bin/env python3
"""Exact owner incidence and physical-window ordered path algebra diagnostics."""
from fractions import Fraction as Q
from random import Random
from itertools import product
from math import prod

def inv(a):
    n=len(a)
    t=[[Q(x) for x in r]+[Q(i==j) for j in range(n)] for i,r in enumerate(a)]
    for j in range(n):
        k=next(i for i in range(j,n) if t[i][j])
        t[j],t[k]=t[k],t[j]
        t[j]=[x/t[j][j] for x in t[j]]
        for i in range(n):
            if i!=j:
                t[i]=[x-t[i][j]*y for x,y in zip(t[i],t[j])]
    return [r[n:] for r in t]
def matprod(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def rtilde(A,patch,u=0):
    n=len(A)
    R=[[Q(0)]*n for _ in range(n)]
    for i in range(n):
        P=patch[i]
        M=inv([[A[j][k]+u*(j==k) for k in P] for j in P])
        for j,p in enumerate(P):R[p][i]=M[j][P.index(i)]
    return R
def matvec(A,b): return [sum(x*y for x,y in zip(row,b)) for row in A]
def transpose(A): return [list(c) for c in zip(*A)]
def sym(A): return [[(x+y)/2 for x,y in zip(a,b)] for a,b in zip(A,transpose(A))]
def subid(A):return [[x-(i==j) for j,x in enumerate(r)] for i,r in enumerate(A)]
def quadratic(A,patch,q,k,ls):
    E=subid(matprod(A,sym(rtilde(A,patch))))
    return prod((-E[a][b] for a,b in zip([q]+ls,ls))) * A[ls[-1]][k]
def linear(A,patch,j,q):
    mean=[-x for x in matvec(transpose(rtilde(A,patch)),j)]
    return matvec(A,mean)[q]+j[q]
def detwindow(A,patch,u,i,x,ls):
    R=rtilde(A,patch,u)
    E=subid(matprod([[v+u*(a==b) for b,v in enumerate(row)] for a,row in enumerate(A)],R))
    return R[i][x]*prod(E[a][b] for a,b in zip([x]+ls,ls+[i]))
def detcov(A,patch,i,ls):
    E=subid(matprod(A,sym(rtilde(A,patch))))
    return prod(E[a][b] for a,b in zip([i]+ls,ls+[i]))

rnd=Random(170131)
n=19
patch={i:list(range(max(0,i-1),min(n,i+2))) for i in range(n)}
# Original possible nearest-neighbor Gram support, fixed as geometry.
neighbors={i:set(patch[i]) for i in range(n)}
count=0
for t in range(30):
    A=[[Q(0)]*n for _ in range(n)]
    for i in range(n):
        A[i][i]=Q(3)+Q(rnd.randrange(1,12),30)
    for i in range(n-1):A[i][i+1]=A[i+1][i]=Q(rnd.randrange(1,13),20)
    j=[Q(rnd.randrange(-10,11),4) for _ in range(n)]
    # Ratios: q=7, repeated x=9, terminal k=11; E chain
    # left roots 7,9,9, last G from 11 to 11. No transitive closure.
    q,k,ls=7,11,[9,9,11]
    left=set([q]+ls[:-1]); P=set([q,k]+ls)
    for p in left:P|=neighbors[p]
    W=set().union(*(set(patch[p]) for p in P))
    # Include genuine row products of linear and det tails.
    for p in neighbors[q]:W|=set(patch[p])
    lD=[8,10,8]
    dcols=set([7,8]+lD)
    for a in dcols:
        W|=set().union(*(set(patch[p]) for p in neighbors[a]))
    B=[r[:] for r in A]; j2=j[:]
    for i in range(n):
        if i not in W:B[i][i]+=Q(11,3);j2[i]+=99
        if i+1<n and i not in W and i+1 not in W:
            B[i][i+1]=B[i+1][i]=Q(1,20)
    assert any(i not in W for i in range(n))
    assert quadratic(A,patch,q,k,ls)==quadratic(B,patch,q,k,ls)
    assert linear(A,patch,j,q)==linear(B,patch,j2,q)
    for u in [Q(0),Q(1,7),Q(2),Q(19)]:
        assert detwindow(A,patch,u,7,8,lD)==detwindow(B,patch,u,7,8,lD)
        assert rtilde(A,patch,u)[7][7]==rtilde(B,patch,u)[7][7]
        count+=2
    assert detcov(A,patch,7,lD)==detcov(B,patch,7,lD)
    count+=3
print(f"{count} exact rational ordered ratio/window/covariance checks PASS")
# Owner A and A' have different selected seed subtypes, same
# intrinsic owner endpoint union. Physical queries derive by
# their genuine radius from those endpoints.
s0={'f':{4,5,9},'b':{12,13},'outside':{9000}}
s1={'first':{4,5,9},'otherOut':{20000},'bond':{12,13}}
u0=set().union(s0['f'],s0['b']);u1=set().union(s1['first'],s1['bond'])
for anchor,r in product(range(-17,41),[10,20,50,100,200,500]):
    assert any(abs(anchor-x)<=r for x in u0)==any(abs(anchor-x)<=r for x in u1)
# Include inactive physical energy factor identity only algebraically.
assert prod([Q(2),Q(7),Q(1)])==prod([Q(2),Q(7)])
assert prod([Q(2),Q(0),Q(7)])==0
print("348 exact owner query incidences; inactive unit and zero likelihood PASS")
