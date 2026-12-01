"""Exact outward two-cap Haar p plus gauge-tree read-six structure."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

def atan_interval(x, terms=14):
    s = sum((-1)**k * x**(2*k+1)/F(2*k+1) for k in range(terms))
    t = s + (-1)**terms * x**(2*terms+1)/F(2*terms+1)
    return min(s,t),max(s,t)

a0,a1=atan_interval(F(1,5))
b0,b1=atan_interval(F(1,239))
pi0,pi1=16*a0-4*b1,16*a1-4*b0  # Machin: pi=16 atan(1/5)-4 atan(1/239)
assert F(3141592653589793,10**15)<pi0<pi1<F(3141592653589794,10**15)
r=F(3,1000)
# Integral x^2/sqrt(1-x^2).  Binomial coefficients divided by 4^k
# are in (0,1]; use geometric pointwise domination for the tail.
I0=sum(F(comb(2*k,k),4**k)*r**(2*k+3)/F(2*k+3) for k in range(5))
I1=I0+r**13/(13*(1-r*r))
p0,p1=4*I0/pi1,4*I1/pi0
def rounded_outward(p, digits, up=False):
    n,d=(p*10**digits).as_integer_ratio()
    k=n//d+(up and n%d>0)
    return f"{k//10**digits}.{k%10**digits:0{digits}d}"
print("exact p interval:",rounded_outward(p0,25),rounded_outward(p1,25,True))
print("leading term:",rounded_outward(8*r**3/(6*pi1),20))

V=list(product(range(3),repeat=4))
def step(x,j,s=1):
    return tuple((v+s*(i==j))%3 for i,v in enumerate(x))
root=(0,0,0,0)
tree=set()
for x in V:
    if x == root: continue
    j=next(i for i in range(4) if x[i])
    tree.add((step(x,j,-1),j))
assert len(tree)==80
deg={}
for x in V:
    for i,j in combinations(range(4),2):
        p={(x,i),(step(x,i),j),(step(x,j),i),(x,j)}-tree
        assert len(p)>=1
        for e in p: deg[e]=deg.get(e,0)+1
assert len(deg)==244 and max(deg.values())==6
print("tree edges",len(tree),"off-tree signs",len(deg),"maximum plaquette reads",max(deg.values()))
toy=sum(F(2)**(s+t+s*t) for s,t in product((-1,1),repeat=2))/4
assert toy==F(19,8) and 1<=toy and toy**2<=F(17,8)**3
print("exact overlapping sign check:",toy)
