"""Exact, small finite arithmetic tests for the R101 sparse angular reduction.

These are algebra/normalization checks, not a simulation of the Wilson law.
Standard-library Python only.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def det(nodes):
    return prod(b-a for a,b in combinations(nodes,2))


def fekete(xs,n):
    if len(xs)<=n:
        return tuple(xs)
    return max(combinations(xs,n),key=det)


def card(nodes,x):
    return tuple(prod((Q(x-y,j-y) for y in nodes if y!=j),start=Q(1)) for j in nodes)


def test_interpolation():
    dims=((-3,-2,-1,0,1,2,3),(-2,0,1,3),(0,),(2,3,6))
    n=3
    nodes=tuple(fekete(xs,n) for xs in dims)
    L=[{x:card(us,x) for x in xs} for xs,us in zip(dims,nodes)]
    for xs,us,ld in zip(dims,nodes,L):
        for x in xs:
            assert max(map(abs,ld[x]))<=1 and sum(ld[x])==1
            assert all(sum(c*j**m for c,j in zip(ld[x],us))==x**m for m in range(len(us)))
            for j,c in enumerate(ld[x]):
                repl=us[:j]+(x,)+us[j+1:]
                assert det(repl)==c*det(us)
    I=tuple(product(*(range(len(ns)) for ns in nodes)))
    u={idx:tuple(us[i] for i,us in zip(idx,nodes)) for idx in I}
    W={i:Q(0) for i in I}
    def basis_value(x):
        return {idx:prod(ld[z][j] for ld,z,j in zip(L,x,idx)) for idx in I}
    def poly(x):
        a,b,c,d=x
        return 1+3*a**2*b-d*a*b**2+4*c+d**2*(2*a**2+b**2)
    def obs(x): # intentionally not in the interpolating polynomial space
        a,b,c,d=x
        return 2**abs(a*b)+Q(1,2+d)+a*d**3+b+c
    lhs=0
    weights=0
    for x in product(*dims):
        w=Q(3*x[0]+2*x[1]*x[3]-1,7+x[3])
        cs=basis_value(x)
        assert sum(cs[i]*poly(u[i]) for i in I)==poly(x)
        lhs+=w*sum(cs[i]*obs(u[i]) for i in I)
        weights+=abs(w)
        for i in I:
            W[i]+=w*cs[i]
    assert lhs==sum(W[i]*obs(u[i]) for i in I)
    assert sum(map(abs,W.values()))<=n**4*weights
    return len(I),prod(map(len,dims))


def test_fourier():
    # Exact Gaussian-integer fourth roots of unity, no floating-point FFT.
    roots=((1,0),(0,1),(-1,0),(0,-1))
    G=tuple(product(range(4),repeat=4))
    V=len(G)
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    def ft(arr,k,sgn):
        vals=[(arr[x],roots[sgn*dot(x,k)%4]) for x in G]
        return (sum(t*z[0] for t,z in vals),sum(t*z[1] for t,z in vals))
    def mult(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
    # Genuine positive definite finite-grid Gram from translated deterministic source.
    f={x:(3 if x[0]==x[2] else 0)-int(x[1]==2)+x[3] for x in G}
    vec={x:V*f[x]-sum(f.values()) for x in G}
    C={h:sum(vec[x]*vec[tuple((v+w)%4 for v,w in zip(x,h))] for x in G) for h in G}
    psi={h:(h[0]+2*h[2]-h[1])*h[3]+int(h==(1,0,0,0)) for h in G}
    spectral=[(k,mult(ft(C,k,-1),ft(psi,k,1))) for k in G]
    assert sum(y[1] for k,y in spectral)==0
    assert sum(y[0] for k,y in spectral)==V*sum(C[h]*psi[h] for h in G)
    assert all(ft(C,k,-1)[0]>=0 and ft(C,k,-1)[1]==0 for k in G)
    assert all(sum(k[1:]==sp for k,_ in spectral)==4 for sp in product(range(4),repeat=3))
    return len(G)


if __name__=="__main__":
    nodes,rows=test_interpolation()
    total=test_fourier()
    for a_inv in (4,16,64,256):
        a=Q(1,a_inv); P=1/a
        assert 1/(a*a*P**3)==a
    # beta-neutral endpoint (1/4); a^(1/4+eta) gives positive exponent.
    assert -2+8*Q(1,4)==0
    assert -2+8*(Q(1,4)+Q(1,32))==Q(1,4)
    print(f"PASS: Fekete determinant swaps, cardinal bounds, tensor reproduction and exact signed weights ({nodes} nodes/{rows} rows); ±DFT and volume normalization on {total} true grid points; joint-sector and ultrasoft powers.")
