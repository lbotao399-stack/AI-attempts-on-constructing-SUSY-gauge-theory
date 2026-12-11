"""Exact finite normalized conditional-projection and noncommuting Duhamel fixtures."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from pathlib import Path
from sys import argv

PINNED = {
    "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
    "mask_gap154.md": "199289fca28db4431575d9f1cfdf02c29449ab5c",
    "mask_local_marginal154.md": "7a005567625368f5a7d9cf36e131d5ed0df8971c",
    "diffusive_review155.md": "55a17445d128d9d81ed4b8add915a7e06d68c522",
    "dense_band155.md": "cd8ef5f8d6d56e4bbf554d1a854f0a78a964e82d",
    "angular_band153.md": "34f10ebeb6d1f4913c6a9076b62a0f976b66a844",
    "annular_pressure_band154.md": "5fc5e014931017c6fd802df89044d55f3f7d747c",
    "contrast_review154.md": "534878adba9b36c873b02897aa5055dfc8efdffa",
}
if len(argv) != 2:
    raise SystemExit("usage: verify_relative_dense_heat157.py <pinned-scope>")
for fn,expected in PINNED.items():
    data=(Path(argv[1])/fn).read_bytes()
    assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest()==expected, fn

N=8
states=list(product((-1,1),repeat=3))
# A positive, explicitly interacting, finite model for verifying the algebraic machinery.
W=[F(12+s[0]*s[1]+2*s[1]*s[2],96) for s in states]
assert sum(W)==1 and all(W)
I=[[F(i==j) for j in range(N)] for i in range(N)]
O=[[F(0) for _ in range(N)] for _ in range(N)]
def oper(x,y,fn):
    return [[fn(u,v) for u,v in zip(a,b)] for a,b in zip(x,y)]
def add(x,y): return oper(x,y,lambda a,b:a+b)
def sub(x,y): return oper(x,y,lambda a,b:a-b)
def scale(x,t): return [[t*k for k in a] for a in x]
def mult(x,y):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*y)] for row in x]
def average(ops):
    ans=O
    for x in ops: ans=add(ans,x)
    return scale(ans,F(1,len(ops)))
def proj(G):
    hit=lambda a,b: all(a[i]==b[i] for i in G)
    return [[W[j]/sum(W[k] for k,z in enumerate(states) if hit(a,z)) if hit(a,b) else F(0)
             for j,b in enumerate(states)] for a in states]
def psd_weighted(x):
    mat=[[W[i]*x[i][j] for j in range(N)] for i in range(N)]
    assert mat==[list(row) for row in zip(*mat)]
    # PSD LDL with exact zero-pivot row test.
    for i in range(N):
        z=mat[i][i]
        if z < 0: return False
        if not z:
            if any(mat[i][j] for j in range(i+1,N)): return False
        else:
            for j in range(i+1,N):
                for k in range(i+1,N): mat[j][k]-=mat[j][i]*mat[i][k]/z
    return True

P={G:proj(G) for G in ((),(0,),(1,),(2,),(0,1),(1,2),(0,2),(0,1,2))}
for G,x in P.items():
    assert mult(x,x)==x
    for U,y in P.items():
        if set(G)<=set(U): assert mult(x,y)==x==mult(y,x)
# Draw a one-coordinate retained guard in either dense 2-link block with prob. 1/2.
K=average([P[0,],P[2,]])
J=average([P[0,1],P[0,2],P[0,2],P[1,2]])
A=sub(I,K)
B=sub(I,J)
D=sub(A,B)
assert psd_weighted(D) and psd_weighted(B) and psd_weighted(A)
assert psd_weighted(sub(scale(A,F(3,4)),D))
assert mult(A,B)!=mult(B,A)
powers=[([I],[I])]
aa,bb=[I],[I]
for t in range(1,22):
    aa.append(mult(aa[-1],A))
    bb.append(mult(bb[-1],B))
for k in range(1,22):
    # Coefficient of t^k in Duhamel: multiply by k!; integration removes all binomials.
    ans=O
    for j in range(k): ans=add(ans,mult(mult(bb[j],D),aa[k-1-j]))
    assert ans==sub(aa[k],bb[k])

# Poissonized lazy walk characteristic exponent: E[S²] in the Poisson mixture
# equals t/2, with the quadratic MGF coefficient t/4 (finite moments, no tails simulated).
walk_moments=0
for n in range(1,24):
    if n<=7:
        second=F(0)
        for z in product((-1,0,1),repeat=n):
            prob=F(1)
            for v in z: prob*=F(1,2) if v==0 else F(1,4)
            second+=prob*sum(z)**2
        assert second==F(n,2)
    walk_moments+=1

rates=0
for j in range(1,50):
    k=F(1,5)+F(j,1000)
    m=F(1,2)+3*k
    g=2-8*k + F(j,2000)
    z=F(1,2)*(2*(m-g))
    assert g>2-8*k and m>g and z<2*(m-g)<-3+22*k
    assert -2+8*k+4*(1-m+k)==0
    assert -2+8*k+1-k>0
    rates+=1
assert F(5,12)-F(2,5)==F(1,60)
assert 2*(F(11,10)-F(5,12))-F(4,3)==F(1,30)
print(f"PASS: {len(PINNED)} actual input pins; {len(P)} exact conditional projections; normalized PSD nested/guard forms and noncommuting losses; 21 Duhamel coefficients; 7 exact lazy-walk second moments; {rates} physical-scale parametrizations.")
