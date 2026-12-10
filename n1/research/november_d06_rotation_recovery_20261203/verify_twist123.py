"""Exact finite algebra checks for actual twisted wall normalization; not a Monte Carlo Wilson proof."""
from fractions import Fraction as F
from itertools import product
from functools import reduce
from operator import xor
from math import prod
G=range(8)

def site_add(x,a,N=4):
    return tuple((v+(i==a))%N for i,v in enumerate(x))

def center_twist(eta,t_old,t_new,N=4):
    # Spatial cut x_s=N-1. Change all crossing links on intervening slices.
    times=set(); t=(t_old+1)%N
    while t!=(t_new+1)%N:
        times.add(t); t=(t+1)%N
    def z(x,a):
        return int(a>0 and ((eta>>(a-1))&1) and x[a]==N-1 and x[0] in times) 
    for x in product(range(N),repeat=4):
        for a in range(4):
            for b in range(a+1,4):
                v=z(x,a)^z(site_add(x,a,N),b)^z(site_add(x,b,N),a)^z(x,b)
                expected=int(a==0 and ((eta>>(b-1))&1) and x[b]==N-1 and (x[0] in (t_old,t_new)) and t_old!=t_new)
                assert v==expected
                yield 1

ns=0
for eta in G:
    for old,new in product(range(4),repeat=2):
        ns+=sum(center_twist(eta,old,new))

# retain actual factor D_eta even at small individual D_0: arbitrary non-product adjoint wall weights
def conv(a,b):return [sum(a[x]*b[x^y] for x in G) for y in G]
def closure(rows):return reduce(conv,rows,[F(i==0) for i in G])
nbridge=0
for k in range(1,9):
    for seed in range(1,12):
        base=[F(1+((w+seed)**2%19),75) for w in range(5)]
        rowsets=[]
        for w in range(5):
            a=[]
            for j in range(k):
                row=[F(1+((j+1)*(i+seed+2*w)**2 % 13)) for i in G]
                if w==0:row[(j+seed)%8]*=1000
                a.append([x/sum(row) for x in row])
            rowsets.append(closure(a))
        u=[sum(base[w]*rowsets[w][j] for w in range(5)) for j in G] 
        assert sum(u)==sum(base)
        nu=[x/sum(base) for x in base];d=[8*x[0] for x in rowsets]
        dn=sum(nu[w]*d[w] for w in range(5))
        mu=[nu[w]*d[w]/dn for w in range(5)]
        assert dn==8*u[0]/sum(u) and sum(mu)==1
        assert sum(mu[w]/d[w] for w in range(5))==sum(u)/(8*u[0])
        f=[F((w+3)**3-35,7) for w in range(5)]
        assert sum(mu[w]*f[w]/d[w] for w in range(5))==sum(nu[w]*f[w] for w in range(5))/dn
        for t in [F(1,1000),F(1,10),F(1),F(4)]:
            assert sum(mu[w] for w in range(5) if d[w]<=t)<=t/dn
        nbridge+=1

# For 8 twisted traces, each actual phase expectation is in [-eps,1]; compare vacuum-sector Fourier to others.
nf=0
for vals in product([F(0),F(1,7),F(1,2),F(1)],repeat=5):
    tw=(F(1),*vals,F(-1,100),F(1,10))
    e=[sum((-1)**((g&k).bit_count()%2)*tw[g] for g in G)/8 for k in G]
    assert sum(e)==1
    for k in G:
        assert e[0]-e[k]==sum(tw[g] for g in G if (g&k).bit_count()%2)/4
        assert e[0]>=e[k]-F(1,100)
    nf+=1

# exact upper-bound arithmetic of the marked subset expansion: three choices (untouched, Y1, -Y0)
nm=0
for n in range(0,10):
    q=F(1,17+n)
    terms=[q**sum(x!=0 for x in ss) for ss in product(range(3),repeat=n)]
    assert sum(terms)==(1+2*q)**n
    if n:
        assert sum(x for x,ss in zip(terms,product(range(3),repeat=n)) if ss[0]==1)==q*(1+2*q)**(n-1)
    nm+=len(terms)
for eps,s in product([F(0),F(1,1000),F(1,8),F(1,2)],repeat=2):
    assert (1+s)/((1-eps)*(1-s))<=1+8*(eps+s)

print(f"exact {ns} cubical center-sheet relocation, {nbridge} wall reweightings, {nf} eight-sector Fourier controls, {nm} signed expansion majorants; rate guards PASS")
