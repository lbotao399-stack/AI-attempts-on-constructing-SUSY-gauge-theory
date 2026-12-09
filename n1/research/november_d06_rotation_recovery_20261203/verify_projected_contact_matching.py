#!/usr/bin/env python3
"""Exact finite checks for R103 projected contact algebra; not a field bound."""
from fractions import Fraction as F
from itertools import product


def tr(A): return tuple(zip(*A))
def matmul(A,B): return tuple(tuple(sum((a*b for a,b in zip(row,col)),F(0)) for col in tr(B)) for row in A)
def add(A,B): return tuple(tuple(a+b for a,b in zip(x,y)) for x,y in zip(A,B))
def times(c,A): return tuple(tuple(c*a for a in x) for x in A)
def ident(n): return tuple(tuple(F(i==j) for j in range(n)) for i in range(n))
def diag_proj(n,i): return tuple(tuple(F(j==k==i) for k in range(n)) for j in range(n))

def test_contacts():
    ntest=0
    for n in (2,3,4,5):
        # symmetric S supplies B^-1 = S²; do not assume P, Q commute with S.
        S=tuple(tuple(F((i+1)*(j+1), n+2)+F(i==j) for j in range(n)) for i in range(n))
        B_inv=matmul(S,S)
        for i,j in product(range(n),repeat=2):
            P,Q=diag_proj(n,i),diag_proj(n,j)
            Hp,Hq=tr(matmul(matmul(S,P),S)),tr(matmul(matmul(S,Q),S))
            c=times(F(1,2),add(matmul(matmul(P,B_inv),Q),matmul(matmul(Q,B_inv),P)))
            lhs=times(F(1,2), add(matmul(Hp,Hq),matmul(Hq,Hp)))
            assert lhs==tr(matmul(matmul(S,c),S))
            ntest+=1
    return ntest


def grassmann_product(k,l):
    if k==l: return None,0
    return (k,l) if k<l else (l,k), 1 if k<l else -1


def test_charge_bilinears():
    """Spin-scalar C on spatial/color labels; exact odd reorder on both charge blocks."""
    ntest=0
    eps=((0,1),(-1,0))
    for n in (1,2,3,4):
        q=2*n
        for a,b in product(range(n),repeat=2):
            K=[[F(0) for j in range(n)] for i in range(n)]
            K[a][b]+=1
            if a!=b: K[b][a]+=1
            one, both={},{}
            def addterm(D,k,l,v):
                key,sign=grassmann_product(k,l)
                if sign: D[key]=D.get(key,F(0))+sign*v
            for i,j in product(range(n),repeat=2):
                for s,t in product(range(2),repeat=2):
                    c=K[i][j]*eps[s][t]
                    # barψ C ψ = u^T ε C v. Other charge block duplicates it.
                    u,v=q*0+2*i+s,q+2*j+t
                    addterm(one,u,v,-c)
                    addterm(both,u,v,-c/2)
                    addterm(both,q+2*i+s,2*j+t,-c/2)
            assert {k:v for k,v in one.items() if v}=={k:v for k,v in both.items() if v}
            ntest+=1
    return ntest


def test_partition():
    ntest=0
    for R in (1,2,3):
        Q=list(product(range(-R,R+1),repeat=4)); V=len(Q)
        f=[sum(x**4 for x in q)+sum(x*x for x in q)**2 for q in Q]
        mean=F(sum(f),V); w=[F(z)-mean for z in f]
        assert not sum(w)
        s=[F(0)]*4
        for q,c in zip(Q,w):
            m=max(map(abs,q)); I=[i for i,x in enumerate(q) if abs(x)==m]
            for i in I: s[i]+=c/len(I)
        assert s==[0]*4
        # Actual axis constants do not need to coincide.
        assert sum(x*k for x,k in zip(s,[F(-2),F(9),F(20,3),F(17)]))==0
        ntest+=len(Q)
    return ntest

if __name__=='__main__':
    print(f'PASS {test_contacts()} exact noncommuting contact products; {test_charge_bilinears()} complete charge mixed-block Grassmann signs; {test_partition()} centered four-grid directional constant cancellations.')
