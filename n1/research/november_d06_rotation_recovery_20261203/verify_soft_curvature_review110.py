"""Independent real-space exact Wilson limiting-stencil audit on coarse 2^4/fine 6^4.
The coarse character is (-1)^(X1+X2); hence translated fine kernels are
constant along directions 3,4 and the remaining array is a 6 by 6 table.
No aliases, cocycle multiplier implementation, numerical eigensolver or floats."""
from fractions import Fraction as Q
from itertools import product
D=range(6); C=list(product(D,D))
def lift(i,j):
    u={z:Q(0) for z in C}
    for X in product(range(2),repeat=4):
        sign=(-1)**(X[0]+X[1])
        for r in product(range(3),repeat=4):
            for a,b in product(range(3),repeat=2):
                z=tuple((3*X[t]+r[t]+a*(t==i)+b*(t==j))%6 for t in range(4))
                if z[2:]==(0,0): u[z[:2]]+=Q(sign,81)
    return u
def dot(u,v): return Q(36,16)*sum(u[z]*v[z] for z in C)
def diff(u,d):
    return {(x,y):u[(x-(d==0))%6,(y-(d==1))%6]-u[x,y] for x,y in C}
def lap(u):
    return {(x,y):4*u[x,y]-u[(x+1)%6,y]-u[(x-1)%6,y]-u[x,(y+1)%6]-u[x,(y-1)%6] for x,y in C}
def solve(b):
    # Nonzero torus eigenvalues are sums of two numbers in {0,1,3,4}.
    assert not sum(b.values()); r=dict(b); x={z:Q(0) for z in C}
    for h in range(1,9):
        x={z:x[z]+r[z]/h for z in C}
        D=lap(r); r={z:r[z]-D[z]/h for z in C}
    assert not any(r.values()) and lap(x)==b
    return x
def currents(ij):
    i,j=ij; u=lift(i,j); zero={z:Q(0) for z in C}
    b=[dict(zero) for _ in range(4)]
    if i<2:b[j]=diff(u,i)
    if j<2:b[i]={z:-v for z,v in diff(u,j).items()}
    return b
faces=[(i,j) for i in range(4) for j in range(i+1,4)]
B=[currents(ij) for ij in faces]
G=[[solve(b) for b in bb] for bb in B]
M=[[sum(dot(b,g) for b,g in zip(bb,gg)) for gg in G] for bb in B]
for i,p in enumerate(faces):
    for j,q in enumerate(faces):
        # Separate longitudinal polarization and the two transverse polarizations.
        target=Q(121,729) if p==q==(0,1) else (
            Q(157,810) if p[1]==q[1] and p[1]>=2 and max(p[0],q[0])<2 else 0)
        assert M[i][j]==target,(p,q,M[i][j],target)
print('PASS: full 6x6 scaled signal covariance at k=(pi,pi,0,0) via integer-grid face lift, divergence and exact Poisson solves; longitudinal 121/729; transverse 2x2 entries 157/810; remaining entries zero (before color factor 4).')
