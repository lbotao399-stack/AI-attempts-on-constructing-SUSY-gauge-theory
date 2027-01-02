"""Finite checks of the simultaneous block and connected-coefficient identities."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import pf, sub


def paths(b):
    return product(range(b),repeat=4)


def walk(u,b):
    if b==3:
        return [1,2,3,4]+[i*(1 if x==2 else -1) for i,x in enumerate(u,1) if x!=1]
    return [step for j in walk([x//3 for x in u],3) for step in (j,)*3]+walk([x%3 for x in u],3)


def block_constants():
    for b in (3,9):
        num=0
        for u in paths(b):
            x=[0]*4
            for step in walk(u,b):
                i=abs(step)-1
                x[i]+=1 if step>0 else -1
                assert 0<=x[i]<b
            assert tuple(x)==u
            num+=1
        assert num==b**4
        assert 3*(b**4-1)+(b**4-1)+4==4*b**4
        assert Q(2,b-1)==1/(b*((1-Q(1,b))/2))
    assert 2*comb(65,2)*Q(1,10**6)<Q(1,100)
    assert Q(99998,100000)**2<1-30*Q(1,10**6)
    assert (Q(99,300)-Q(1,100))**2/2 > Q(2,100000)+14*Q(1,300)
    assert Q(1,300)**2>Q(1,100000)
    assert 3*Q(1,6)-4*Q(1,6)**3<Q(1,2)
    alpha=Q(1,10**9)
    assert 840*alpha/(1-alpha)+64*alpha/(1-64*alpha) < Q(1,200000)


def fourth():
    weights=[Q(i,15) for i in range(1,6)]
    matrices=[[[((i-k)**2-(j-k)**2)**3+(i-j)*k**2 for j in range(8)]
               for i in range(8)] for k in range(5)]
    def mean(values):
        return sum(v*w for v,w in zip(values,weights))
    def pair(i,j):
        return mean(a[i][j] for a in matrices)
    def cov(i,j,k,l):
        return mean((a[i][j]-pair(i,j))*(a[k][l]-pair(k,l)) for a in matrices)
    avg=[[pair(i,j) for j in range(8)] for i in range(8)]
    nonzero=False
    for slots in combinations(range(8),4):
        i,j,k,l=slots
        raw=mean(pf(sub(a,slots,slots)) for a in matrices)
        connected=cov(i,j,k,l)-cov(i,k,j,l)+cov(i,l,j,k)
        assert raw==pf(sub(avg,slots,slots))+connected
        nonzero |= bool(connected)
    assert nonzero


def cluster():
    # All connected labelled graphs on up to five vertices, sorted by Kruskal tree.
    for n in range(2,6):
        edges=list(combinations(range(n),2))
        connected={}
        for mask in range(1<<len(edges)):
            sets=list(range(n))
            tree=[]
            for k,(i,j) in enumerate(edges):
                if mask>>k&1 and sets[i]!=sets[j]:
                    x,y=sets[i],sets[j]
                    sets=[x if z==y else z for z in sets]
                    tree.append(k)
            if len(tree)==n-1:
                connected.setdefault(tuple(tree),[]).append(mask)
        assert len(connected)==n**(n-2)
        for masks in connected.values():
            assert abs(sum((-1)**m.bit_count() for m in masks))<=1
            assert len(masks)==1<<(max(masks).bit_count()-min(masks).bit_count())


if __name__=='__main__':
    block_constants()
    fourth()
    cluster()
    print('all 81 and 6561 hierarchical paths, width-nine constants, 70 fourth degrees, tree intervals passed')
