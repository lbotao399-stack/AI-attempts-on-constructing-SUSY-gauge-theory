#!/usr/bin/env python3
"""Exact Q(i) rank of actual gamma correction from lambda D_nu Dirac to F lambda lambda."""
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement
Z=(F(0),F(0)); ONE=(F(1),F(0)); M=(-F(1),F(0)); I=(F(0),F(1)); NI=(F(0),-F(1))
# Literal ActualFiniteSU2OverlapU01.gammaSpin, Git9287938d111acdb9cd5f71a1e66870e27af6f243.
G=[[[Z,Z,Z,NI],[Z,Z,NI,Z],[Z,I,Z,Z],[I,Z,Z,Z]],
   [[Z,Z,Z,M],[Z,Z,ONE,Z],[Z,ONE,Z,Z],[M,Z,Z,Z]],
   [[Z,Z,NI,Z],[Z,Z,Z,I],[I,Z,Z,Z],[Z,NI,Z,Z]],
   [[Z,Z,ONE,Z],[Z,Z,Z,ONE],[ONE,Z,Z,Z],[Z,ONE,Z,Z]]]
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[0],-a[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):return (a[0]/(a[0]**2+a[1]**2),-a[1]/(a[0]**2+a[1]**2))

def matmul(a,b):
    out=[]
    for i in range(4):
        row=[]
        for j in range(4):
            s=Z
            for k in range(4):s=add(s,mul(a[i][k],b[k][j]))
            row.append(s)
        out.append(row)
    return out

def rank(rows):
    piv={}; inds=[]
    for i,col in enumerate(rows):
        row=list(col)
        for k,r in piv.items():
            if row[k]!=Z:
                q=row[k];row=[add(x,neg(mul(q,y))) for x,y in zip(row,r)]
        k=next((i for i,x in enumerate(row) if x!=Z),None)
        if k is not None:
            inds.append(i);piv[k]=[mul(x,inv(row[k])) for x in row]
    return len(piv),inds,sorted(piv)

def main():
    for a,b in product(range(4),repeat=2):
        x,y=matmul(G[a],G[b]),matmul(G[b],G[a])
        assert all(add(x[i][j],y[i][j])==(F(2 if a==b and i==j else 0),F(0)) for i,j in product(range(4),repeat=2))
    out=[(mu,nu,s,t) for mu,nu in combinations(range(4),2) for s,t in combinations_with_replacement(range(4),2)]
    ix={x:i for i,x in enumerate(out)}
    cols=[]
    for nu,a,b in product(range(4),repeat=3):
        row=[Z]*60
        for mu,d in product(range(4),repeat=2):
            if mu==nu:continue
            k=ix[(*sorted((nu,mu)),*sorted((b,d)))];q=G[mu][a][d]
            # Overall 1/2 is nonzero and ignored for rank. F antisymmetric; epsilon lambda-lambda symmetric spin.
            row[k]=add(row[k],q if nu<mu else neg(q))
        cols.append(row)
    r,c,p=rank(cols)
    assert r==50
    assert rank(list(zip(*cols)))[0]==r
    minor=[[cols[j][i] for i in p] for j in c]
    assert rank(minor)[0]==r
    print('PASS actual Euclidean gamma Clifford matrix identities')
    print('PASS Q(i) rank',r,'in 64 -> 60 correction graph, exact independent pivot minor',len(c),'x',len(p))
    print('PASS ranks of transpose and chosen minor agree')
    print('w=5 EOM/freeNull dims both142; intersection',142-r,'sum',142+r)
    print('cumulative through w=5 dims both198; intersection',198-r)
if __name__=='__main__':main()
