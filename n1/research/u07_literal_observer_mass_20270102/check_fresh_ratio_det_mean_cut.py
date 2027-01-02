"""Exact finite roster, physical root metric, and half-chain bound diagnostics.
Only a small test geometry and synthetic nonnegative matrices, not RG data."""
from fractions import Fraction as Q
from itertools import product
L=3;m=3;n=L*m
cols=list(product(range(n),range(2),range(3)))
# Physical dimension represented by first coordinate, axis labels and two
# distinct centered cells; actual translation proof covers four axes.
parent=lambda x:((x+(L-1)//2)//L)%m
dist=lambda a,b:min((parent(a[0])-parent(b[0]))%m,(parent(b[0])-parent(a[0]))%m)
D=lambda xs:sum(dist(a,b) for a,b in zip(xs,xs[1:]))
tr=lambda a:((a[0]+L)%n,a[1],a[2])
active=[a for a in cols if parent(a[0])!=0]
activeTr={tr(a) for a in active}
assert len(activeTr)==len(active)
# Actual readonly chain degree k+1 and all repeated numbered nodes.
checks=0; keep=0
for i,j,x in product(active,active,cols):
    for l in ([],[x],[i],[j]):
        xs=[i,x]+l+[j]; ys=list(map(tr,xs))
        assert ys[0] in activeTr and ys[-1] in activeTr
        assert D(xs)==D(ys)
        for K,R in product(range(3),range(4)):
            same=(len(l)+1<=K and D(xs)<=R)
            assert same==(len(l)+1<=K and D(ys)<=R)
            keep+=same;checks+=1
# Both window branches, actual closed path start reused.
dc=0
for ref,i,x in product((False,True),cols,cols):
    for w in ([],[i],[x]):
        xs=[i,x]+w+[i]; ys=list(map(tr,xs))
        assert ys[0]==ys[-1] and D(xs)==D(ys)
        dc+=1
# Exact nonnegative half-price chain upper bound at any prescribed node
# including repeated endpoints and rooted closure. Nonsymmetric E.
G=range(5)
E=[[Q(1+(2*i+j)%5,200) for j in G] for i in G]
A=[[Q(1+(i+3*j)%5,30) for j in G] for i in G]
cap=lambda T:max(max(sum(row) for row in T),max(sum(row[j] for row in T) for j in G))
e=cap(E);b=cap(A)
assert e<Q(1,2)
def ep(xs):
    z=Q(1)
    for a,c in zip(xs[:-2],xs[1:-1]):z*=E[a][c]
    return z*A[xs[-2]][xs[-1]]
def closed(xs):
    z=Q(1)
    for a,c in zip(xs,xs[1:]):z*=E[a][c]
    return z*E[xs[-1]][xs[0]]
price=0
for p in range(1,5):
    vals={r:Q(0) for r in G};det={r:Q(0) for r in G}
    for xs in product(G,repeat=p+2):
        w=ep(xs)
        for r in set(xs):vals[r]+=w
    for xs in product(G,repeat=p):
        w=closed(xs)
        for r in set(xs):det[r]+=w
    for r in G:
        assert vals[r]<=(p+2)*e**p*b
        assert det[r]<=p*e**p
        price+=2
print(f"{checks} exact ordered ratio keep/metric tests ({keep} retained), {dc} closed determinant path checks, {price} rooted nonsymmetric half-chain bounds")
