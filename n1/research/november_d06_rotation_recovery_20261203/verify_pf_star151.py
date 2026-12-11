"""Finite original-hop exterior algebra and independent sphere-moment checks."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from math import comb, factorial
from pathlib import Path
import hashlib, sys, random

PINS = {
 'compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43',
 'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
 'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
 'ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1',
 'staple_ward149.md':'0166cdd819781e02cd6d8e347b6b6e9a89790dce',
 'full_star150.md':'3dff2c43c1121c4d860eab494fdb6ccb7f3c32b2',
 'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
}
root=Path(sys.argv[1])
for f,d in PINS.items():
    raw=(root/f).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==d

# Weight multiplicity of Lambda^k(C^2 x adj) by direct occupation, then
# invert irreducible SU2 characters on the maximal torus.
expected=[(1,0,0),(0,2,0),(1,3,1),(4,2,2),(1,3,1),(0,2,0),(1,0,0)]
for k,counts in enumerate(expected):
    weights=Counter(sum(x) for x in combinations([-1,0,1]*2,k))
    assert max(map(abs,weights))<=2
    assert tuple(weights[j]-weights[j+1] for j in range(3))==counts
    assert sum((2*j+1)*n for j,n in enumerate(counts))==comb(6,k)

def pf(A):
    # Skew pivot Schur identity including permutation sign, exact arithmetic.
    a=[[Q(v) for v in row] for row in A]; out=Q(1)
    while a:
        n=len(a); j=next((j for j in range(1,n) if a[0][j]),None)
        if j is None:return Q(0)
        if j!=1:
            a[1],a[j]=a[j],a[1]
            for row in a:row[1],row[j]=row[j],row[1]
            out=-out
        b=a[0][1];out*=b
        a=[[a[i][j]+(a[i][0]*a[1][j]-a[i][1]*a[0][j])/b
                for j in range(2,n)] for i in range(2,n)]
    return out

def p2(c,s,k):
    re,im=Q(1),Q(0)
    for _ in range(k):re,im=re*c-im*s,im*c+re*s
    return re,im

def basis(c,s,ks):
    return [Q(1)]+[v for k in ks for v in p2(c,s,k)]

def solve(A,b):
    a=[list(row)+[z] for row,z in zip(A,b)]; n=len(a)
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i]);a[i],a[j]=a[j],a[i]
        a[i]=[x/a[i][i] for x in a[i]]
        for j in range(n):
            if j!=i:
                f=a[j][i];a[j]=[x-f*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]

# An actual adjoint rotation through phi=2 theta (quaternion fundamental
# angle theta). Embed the two transmission spin copies into an independent
# skew 12-row finite fixture, with arbitrary skew off-link coefficients.
def quat_stereo(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)
def marks(base,c,s):
    C,S=p2(c,s,2)
    R=((C,-S,0),(S,C,0),(0,0,1))
    a=[list(r) for r in base]
    for copy in range(2):
        for i in range(3):
            for j in range(3):
                x=copy*3+i;y=6+copy*3+j
                a[x][y]+=R[i][j];a[y][x]-=R[i][j]
    vacuum=pf(a)
    # Independent cofactor (one skew-pair addition); multiply by a two-
    # adjoint-entry coefficient, like a two-hop J with this angular degree.
    a[2][8]+=1;a[8][2]-=1
    co=pf(a)-vacuum
    gauge=(2*c*s+c+3*s*s)*vacuum
    return vacuum, co, gauge-Q(1,2)*co*C*C

# Rational sample angle roster, distinct both mod 2pi and mod pi.
st=[quat_stereo(Q(i,25)) for i in range(-13,16)]
nchecked=0
for seed in range(3):
    rng=random.Random(31415+seed)
    a=[[0]*12 for _ in range(12)]
    for i,j in combinations(range(12),2):
        a[i][j]=rng.randrange(-3,4);a[j][i]=-a[i][j]
    ys=[marks(a,*z) for z in st]
    for idx,ks in enumerate(([2,4],[2,4],list(range(1,9)))):
        n=1+2*len(ks)
        M=[basis(*z,ks) for z in st]
        coeff=solve(M[:n],[y[idx] for y in ys[:n]])
        assert all(sum(x*y for x,y in zip(r,coeff))==yp[idx] for r,yp in zip(M,ys))
        if idx==0: assert any(coeff[-2:]) # spin2 is genuinely attainable on a fixture
        nchecked+=len(st)-n

# Independent exact coefficient expansion: normalized Haar S^3 moments of
# t=u·n are Catalan_k / 4^k on even powers. U_l is the unnormalized zonal
# character. Integrate the exponential formally and compare l<=8 directly
# with 2(l+1) I_(l+1)(kappa)/kappa at 27 different Taylor orders.
def moment(k):
    return Q(0) if k%2 else Q(comb(k,k//2),4**(k//2)*(k//2+1))
P=[[1],[0,2]]
for l in range(2,9):
    row=[0]+[2*x for x in P[-1]]
    for i,x in enumerate(P[-2]):row[i]-=x
    P.append(row)
for l,coef in enumerate(P):
    for n in range(27):
        lhs=sum(c*moment(n+j) for j,c in enumerate(coef))/factorial(n)
        rhs=Q(0)
        if n>=l and (n-l)%2==0:
            k=(n-l)//2
            rhs=Q(l+1,2**n*factorial(k)*factorial(k+l+1))
        assert lhs==rhs,(l,n,lhs,rhs)
print(f'PASS {len(PINS)} source blobs; 64 true adjoint exterior occupations; 3 skew 12-row fixtures, {nchecked} held-out rational harmonic fits; 243 exact Bessel/Haar coefficients.')
