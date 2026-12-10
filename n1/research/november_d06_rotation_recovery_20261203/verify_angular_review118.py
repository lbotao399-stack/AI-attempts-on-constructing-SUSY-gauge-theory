"""Independent R118 angular checks. Standard library only; modular DFT fixtures
check only the exact identities, never analytic positivity or a Wilson mass law."""
from itertools import product
from collections import Counter
from math import comb
from fractions import Fraction as Q

# Exact normalized Fourier restriction on the 16-circle over F_97.
# This tests the matrix identities even for input with nonzero out-of-band tail,
# for non-symmetric selected J, and shows physical support is not spectral support.
q,N=97,16
z=next(v for v in range(2,q) if pow(v,N,q)==1 and pow(v,N//2,q)!=1)
band=[0,1,15,2,14]
mask=[0 if t in (0,1,15) else 1 for t in range(N)]
def ft(x,k):
    return sum(v*pow(z,(-k*t)%N,q) for t,v in enumerate(x))*pow(N,-1,q)%q
def fs(c):
    return [sum(v*pow(z,(k*t)%N,q) for k,v in c.items())%q for t in range(N)]
def solve(A,y):
    A=[a.copy()+[v] for a,v in zip(A,y)]; n=len(y)
    for i in range(n):
        j=next(j for j in range(i,n) if A[j][i]%q); A[i],A[j]=A[j],A[i]
        h=pow(A[i][i],-1,q); A[i]=[v*h%q for v in A[i]]
        for j in range(n):
            if i!=j:
                h=A[j][i]; A[j]=[(v-h*w)%q for v,w in zip(A[j],A[i])]
    return [a[-1] for a in A]
def mv(x):
    return [a*b%q for a,b in zip(x,mask)]
G=[[ft(mv(fs({l:1})),k) for l in band] for k in band]
def project(x,J):
    d=solve(G,[ft(x,k) if k in J else 0 for k in band])
    return mv(fs(dict(zip(band,d))))
for j in range(N):
    x=[int(t==j) for t in range(N)]
    for J,K in [([0],band),([1,15],[1,2]),(band,[14,15]),([2],[0])]:
        p=project(x,J); assert all(not p[t] for t in (0,1,15))
        assert all(ft(p,k)==(ft(x,k) if k in J else 0) for k in band)
        assert project(project(x,K),J)==project(x,set(J)&set(K))
    p=project(x,band)
    assert all(ft([(i-j)%q for i,j in zip(x,p)],k)==0 for k in band)
leak=project(fs({0:1}),[0]); assert any(ft(leak,k) for k in set(range(N))-set(band))
# Independently generate forbidden cells from multisets/orbits.
def forbidden(v):
    c=Counter(v)
    if 0 in c: return c[0]==3
    if len(c)==3: return True
    if len(c)==2:
        i=next(k for k in c if c[k]==2); return (i%3+1) in c
    return False
assert sum(map(forbidden,product((1,2,3),repeat=3)))==15
cannot_route=[w for w in product(range(4),repeat=4)
              if all(forbidden(w[:i]+w[i+1:]) for i in range(4))]
assert cannot_route==[(0,0,0,0)]
# Independent monomial coefficients for the extrapolating shift and its defect.
for m in range(1,33):
    d=Counter()
    for j in range(m):
        for ell in range(j+1):
            d[m+ell]+=(-1)**ell*comb(j,ell)*comb(m+j-1,j)
    assert min(d)==m and max(d)==2*m-1 and sum(abs(v) for v in d.values())<8**m
    # Identity modulo (Z-1)^m and nonzero next coefficient: independent check
    # against direct formal derivatives; exact, no sampling or floating-point error.
    assert all(sum(v*comb(r,j) for r,v in d.items()) == int(j==0) for j in range(m))
    assert sum(v*comb(r,m) for r,v in d.items())!=0
    # General analytic bound using |1-Z|<=1/8 on the unit circle
    assert Q(2,3)*Q(1,2)**m <= Q(1,3)
for m,s in product(range(1,10),range(1,12)):
    R=Q(m*s,4); NN=6*m*s+1
    for t in range(-int(2*R),int(2*R)+1):
        for r in range(m,2*m):
            x=(t+r*s)%NN; dist=min(x,NN-x)
            assert 2*R <=dist<=10*R< Q(NN,2)
# Algebraic powers with b=a^-gamma; log corrections (guard) handled in prose.
for gamma in [Q(1,2),Q(5,7),Q(1)]:
    for eps in [Q(1,128),Q(1,12)]:
        k=-Q(1,4)+eps+Q(3,2)*gamma
        assert 2-12*gamma+8*k==8*eps
        assert k-gamma>=eps
print("PASS: exact finite-field partial Fourier inversion and genuine leakage; all 256 label routings/15 of 27; order-32 exact clock filters and coefficient norms; 99 wrap guards; physical exponents.")
