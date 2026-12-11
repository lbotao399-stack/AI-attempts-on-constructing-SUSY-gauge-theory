"""Exact finite certificate only; no inference of Wilson decay from examples."""
from fractions import Fraction as F
from math import comb
from hashlib import sha256

# Verify exact Chebyshev decomposition J^t including the parity: step size is one half.
def cheb(n,u):
    if not n: return F(1)
    a,b=F(1),u
    for _ in range(1,n): a,b=b,2*u*b-a
    return b
for t in (1,2,3,8,17,32):
    for x in [F(0),F(1,7),F(4,5),F(1)]:
        weights=[F(comb(2*t,j),4**t) for j in range(2*t+1)]
        coeff=[cheb(abs(j-t),2*x-1) for j in range(2*t+1)]
        assert sum(w*c for w,c in zip(weights,coeff))==x**t
        for m in (0,2,7):
            tail=sum(w for j,w in enumerate(weights) if abs(j-t)>m)
            rep=sum(w*c for j,(w,c) in enumerate(zip(weights,coeff)) if abs(j-t)<=m)+tail
            assert abs(rep-x**t)<=2*tail and abs(rep)<=1
# True full product-reference Ising toy with finite distance-two interaction INSIDE dense colors.
# Every fourth spin is conditionally independent. Periodic n=12, opposite readers 0,6.
n=12; Ω=range(1<<n)
def sign(z,i): return 1 if z>>(i%n)&1 else -1
def hits(z,j): return sum(sign(z,i)==sign(z,i+j) for i in range(n))
w=[(2**hits(z,1))*(3**hits(z,2)) for z in Ω]; Z=sum(w)
def partitions(mod):
    out=[]
    for color in range(mod):
        mask=sum(1<<i for i in range(color,n,mod))
        parts={}
        for z in Ω: parts.setdefault(z&~mask,[]).append(z)
        out.append([(states,sum(w[z] for z in states)) for states in parts.values()])
    return out
dense=partitions(2); thin=partitions(4)
def map_one(x,parts):
    y=[F(0)]*len(x)
    for states,W in parts:
        v=sum(w[z]*x[z] for z in states)/W
        for z in states: y[z]=v
    return y
def J(x):
    ys=[map_one(x,p) for p in thin]; return [sum(t)/4 for t in zip(*ys)]
def inner(x,y): return sum(wx*a*b for wx,a,b in zip(w,x,y))/Z
f=[F(sign(z,0)) for z in Ω]; g=[F(sign(z,6)) for z in Ω]
assert sum(w[z]*f[z] for z in Ω)==0
target=inner(f,g); assert 0<target<1
g1=J(g); g2=J(g1); g3=J(g2)
assert all(inner(f,h)==target for h in (g1,g2,g3))  # exact contact cancellation until cones touch
g4=J(g3); assert inner(f,g4)!=target # first allowed change is actually present
assert inner(J(f),J(g))==inner(f,g2) # two positive Markov predictors
def variance(x,parts): return inner(x,x)-inner(map_one(x,parts),x)
denseloss=sum(variance(g2,z) for z in dense)/2
thinloss=sum(variance(g2,z) for z in thin)/4
assert 0<thinloss<denseloss and g1!=map_one(g,dense[0])
# Numerical values deliberately unnecessary; save exact inequality reproduction hash.
print('exact binomial/Chebyshev heat and tail for 6 positive times x 4 eigenvalues x 3 truncations')
print('4096-state radius-two coupled law: exactly unchanged moments j=0..3; nonzero change at j=4; true distinct nested projection energies')
print(sha256(str((target,denseloss,thinloss)).encode()).hexdigest())
