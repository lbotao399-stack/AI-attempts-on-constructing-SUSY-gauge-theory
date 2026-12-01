"""Exact wrapped corner tree and rational Haar support obstruction; no integration."""
from itertools import product
from fractions import Fraction as F
from math import log10

sites=list(product(range(3),repeat=4))
root=(0,)*4
n=len(sites)
hop=lambda x,j:tuple((u+(j==i))%3 for i,u in enumerate(x))
positive={(x,j) for x in sites for j in range(4)}
tree={}
depth={root:0}
for x in sites:
    if x==root: continue
    j=max(i for i,a in enumerate(x) if a)
    p=tuple(u-(i==j) for i,u in enumerate(x))
    assert hop(p,j)==x
    tree[x]=(p,j)
    depth[x]=depth[p]+1
used=set(tree.values())
edges=positive-used
assert n==81 and len(positive)==324 and len(used)==80 and len(edges)==244
assert max(depth.values())==8
assert not any(j==0 and p[0]==2 for p,j in used)
x,y=(0,0,0,0),(1,1,1,1)
marks={(hop(x,2),1),(hop(y,2),1)}
varied={((0,0,1,1),2),((0,0,1,2),2)}
assert (marks|varied)<=edges
print("sites, positive links, forest links, independent cycles, max path depth",n,len(positive),len(used),len(edges),max(depth.values()))
print("real dimensions before, based quotient, generic root quotient",3*len(positive),3*len(edges),3*len(edges)-3)
print("all nonidentity witness links are outside the gauge-fixing tree")
rho=F(1,10**23); R=F(1,10**16)
cap_lower=lambda r:F(21,100)*r**3
cap_upper=lambda r:F(22,100)*r**3
M=F(47,100)**486/9
large=cap_lower(R)**244
net=1/cap_lower(rho/4)
for scale,copy,k,label in [
    (1,F(1),4400,"same-size based cycle cells"),
    (2,net,4000,"same-size cycle cells + root-orbit saturation"),
    (17,F(1),3500,"image of original cells in based quotient"),
    (18,net,3400,"image of original cells + root-orbit saturation"),
]:
    assert scale*rho<R
    small=4*copy*cap_upper(scale*rho)**244
    lo=(large-small)*M*F(5,10**11)
    hi=small*193*F(9)**486
    assert lo > hi*10**k
    ratio=lo/hi
    # Diagnostic only; the comparisons above are exact integer/rational.
    print(label,"exterior/caps > 10^",k,"rigorous ratio lower log10 approx",
          log10(ratio.numerator)-log10(ratio.denominator))
