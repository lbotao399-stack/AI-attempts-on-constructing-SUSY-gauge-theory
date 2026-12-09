"""Independent exact exterior saturation check for the R108 root log review."""
from fractions import Fraction as F
from itertools import product

# z0,z1 (external), x0,x1 (physical), in this order.
def prod(a,b):
    out={}
    for i,ai in a.items():
        for j,bj in b.items():
            if i&j: continue
            s=sum((j%k).bit_count() for k in (1,2,4,8) if i&k)
            out[i|j]=out.get(i|j,0)+(-1)**s*ai*bj
    return {i:v for i,v in out.items() if v}
def add(a,b,scale=1):
    return {i:a.get(i,0)+scale*b.get(i,0) for i in set(a)|set(b) if a.get(i,0)+scale*b.get(i,0)}
def weighted(x,sc):
    return {i:sc*v for i,v in x.items() if sc*v}
def atom(m,a,b,t):
    # e^(m xx) times e^(az0x0 + bz1x1 + t xx).
    B={5:a,10:b,12:t}
    B2=prod(B,B)
    assert not prod(B2,B)
    numerator=prod({0:1,12:m},add(add({0:1},B),B2,F(1,2)))
    return {i%4:c for i,c in numerator.items() if i&12==12}
n=0
for m,a,b,t in product(range(-2,3),repeat=4):
    terms=atom(m,a,b,t)
    assert terms.get(0,0)==m+t and terms.get(3,0)==-a*b
    n+=1
# One negative vacuum atom or a vacuum-zero but source-saturated atom removed.
# Log in z0 z1 at fixed commuting t is log(C)+z0z1 D/C;
# cut vs uncut: own vacuum changes scalar, not this coefficient.
for mbad,t in product((-1,0),[F(0),F(1,128),F(-1,128)]):
    w=F(1,2048); mgood=1; Z0=mgood+w*mbad
    G=atom(1,1,1,t)
    S=weighted(add(G,atom(mbad,-2,1,t),w),1/Z0)
    T=weighted(G,1/Z0); T0=1/Z0
    assert T0>0 and S[0]>0 and T[0]>0
    actual=S[3]/S[0]-T[3]/T[0]
    check=(-1+2*w)/(1+w*mbad+(1+w)*t)+1/(1+t)
    assert actual==check
print(f'PASS {n} exact signed Berezin exponent/saturation checks; 6 signed or vacuum-zero cut-log checks')
