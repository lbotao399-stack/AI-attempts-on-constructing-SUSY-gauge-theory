"""Exact finite sanity checks for the original complete-support tree proof.

Tests the BFS Penrose partition intervals including arbitrary missing
physical-overlap edges, and the rooted labelled factorial recursion with
repeated actual coefficient names; the mathematical proof is separate.
"""
from itertools import combinations, product
from fractions import Fraction
from math import factorial
from collections import deque
import random

def canonical(n, E):
    adj=[[] for _ in range(n)]
    for a,b in E:
        adj[a].append(b);adj[b].append(a)
    d=[-1]*n;d[0]=0;q=deque([0])
    while q:
        a=q.popleft()
        for b in adj[a]:
            if d[b]<0:d[b]=d[a]+1;q.append(b)
    if -1 in d:return None
    p=[None]+[min(a for a in adj[b] if d[a]==d[b]-1) for b in range(1,n)]
    T=frozenset(tuple(sorted((i,p[i]))) for i in range(1,n))
    return T,d,p

def penrose_interval(H, d, p):
    P=[]
    for a,b in H:
        if d[a]==d[b]:P.append((a,b))
        elif abs(d[a]-d[b])==1:
            lo,hi=(a,b) if d[a]<d[b] else (b,a)
            if lo>=p[hi]:P.append((a,b))
    return frozenset(P)

def subsets(seq):
    seq=list(seq)
    for k in range(len(seq)+1):
        for s in combinations(seq,k):yield frozenset(s)

graph_cases=interval_cases=0
for n in range(1,6):
    K=list(combinations(range(n),2))
    for H in subsets(K):
        by={}
        for G in subsets(H):
            can=canonical(n,G)
            if can is None:continue
            T,d,p=can
            by.setdefault(T,[penrose_interval(H,d,p),set()])[1].add(G)
        graph_cases+=1
        signed=0
        for T,(P,group) in by.items():
            assert T<=P
            assert group=={T|extra for extra in subsets(P-T)}
            s=sum((-1)**len(G) for G in group)
            assert s==((-1)**(n-1) if P==T else 0)
            signed+=s;interval_cases+=1
        assert abs(signed)<=len(by)

# Nontrivial true physical overlap and repeated names; use exact 
# small weights and truncated generating-function coefficients.
supports=[frozenset([0,1]),frozenset([1,2]),frozenset([2])]
w=[Fraction(2,41),Fraction(3,43),Fraction(5,47)]
A=lambda a,b:bool(supports[a]&supports[b])
M=5
def mul(x,y):
    return [sum(x[i]*y[n-i] for i in range(n+1)) for n in range(M+1)]
def exp0(x):
    assert x[0]==0
    out=[Fraction(1)]+[Fraction(0)]*M
    pw=out[:]
    for k in range(1,M+1):
        pw=mul(pw,x)
        out=[a+b/factorial(k) for a,b in zip(out,pw)]
    return out

def prufer_tree(n, code):
    leaves=[1]*n
    for q in code:leaves[q]+=1
    E=[]
    for j in code:
        l=next(i for i in range(n) if leaves[i]==1)
        E.append((l,j));leaves[l]-=1;leaves[j]-=1
    E.append(tuple(i for i in range(n) if leaves[i]==1))
    return E

def height(n,E):
    return max(canonical(n,E)[1])
tree_coeff_cases=0
T=[[Fraction(0),v]+[Fraction(0)]*(M-1) for v in w]
for h in range(M):
    expected=[[Fraction(0)]*(M+1) for _ in w]
    for n in range(1,M+1):
        trees=[[]] if n==1 else [
            prufer_tree(n,code) for code in product(range(n),repeat=n-2)]
        trees=[E for E in trees if height(n,E)<=h]
        for labels in product(range(len(w)),repeat=n):
            v=Fraction(1)
            for label in labels:v*=w[label]
            count=sum(all(A(labels[i],labels[j]) for i,j in E) for E in trees)
            expected[labels[0]][n]+=count*v/factorial(n-1)
    assert T==expected,(h,T,expected)
    tree_coeff_cases+=len(w)*M
    nextT=[]
    for a in range(len(w)):
        exponent=[sum(T[b][n] for b in range(len(w)) if A(a,b)) for n in range(M+1)]
        exp=exp0(exponent)
        nextT.append([Fraction(0)]+[w[a]*exp[n-1] for n in range(1,M+1)])
    T=nextT
print("Exact BFS Penrose check:",graph_cases,"overlap graphs;",interval_cases,"canonical tree intervals")
print("Exact repeated-label rooted factorial check:",tree_coeff_cases,"fixed-height coefficients")
print("PASS all finite rational checks; no claim beyond mathematical source scope.")
