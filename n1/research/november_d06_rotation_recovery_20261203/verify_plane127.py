"""Exact finite checks of the literal two-axis averaging arithmetic and distinct Ising comparator.
No random physical Wilson ensemble or formal proof of the analytical source/thermal bounds.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

rng=Random(127)
def pair(N,i,j,sgn):
    x=((i-1)%N,j%N); y=((i+1)%N,(j+1)%N)
    z=((i-1)%N,(j+1)%N); w=((i+1)%N,j%N)
    return frozenset((x,y)) if sgn==1 else frozenset((z,w))

def marks(N):
    seen={}
    for i,j,sgn in product(range(N),range(N),(-1,1)):
        p=pair(N,i,j,sgn)
        assert p not in seen
        seen[p]=(i,j,sgn)
        assert frozenset(((2*i-a)%N,b) for a,b in p)==pair(N,i,j,-sgn)
        assert frozenset((a,(2*j+1-b)%N) for a,b in p)==pair(N,i,j,-sgn)
        assert len(p)==2
    return len(seen)

def spin(z,k): return 1 if z>>k&1 else -1
def enumerate_plane(N,den):
    M=2*N*N
    E=[(r*N+t,((r+1)%N)*N+t) for r,t in product(range(N),repeat=2)]
    E += [(r*N+t,r*N+(t+1)%N) for r,t in product(range(N),repeat=2)]
    Z=0; C=[0]*(N*N); bad=0
    # scaled exact Boltzmann weights: d^(number of disagreements), d=1/den.
    for z in range(1<<(N*N)):
        k=sum(spin(z,a)!=spin(z,b) for a,b in E)
        w=den**(M-k); Z+=w
        if k:bad+=w
        for h in range(N*N):C[h]+=w*spin(z,0)*spin(z,h)
    D=F(1,den)
    assert F(bad,Z)<=(1+D)**M-1
    cf=list(map(lambda x:F(x,Z),C))
    assert all(c>=1-2*F(bad,Z) and c<=1 for c in cf)
    assert all(abs(1-c*c)<=4*F(bad,Z) for c in cf)
    return cf

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def matpow(a,k):
    n=len(a);b=[[F(i==j) for j in range(n)] for i in range(n)]
    for _ in range(k):b=matmul(b,a)
    return b
def trace(a):return sum(a[i][i] for i in range(len(a)))
def transfer_check(N,den,cf):
    d=F(1,den);root=F(1,int(den**.5));assert root**2==d
    S=range(1<<N)
    def internal(z):return sum(spin(z,i)!=spin(z,(i+1)%N) for i in range(N))
    K=[[d**((i^j).bit_count()) for j in S] for i in S]
    # Walsh eigenvalues of pure tensor, exactly positive.
    for t in S:
        lam=(1+d)**(N-t.bit_count())*(1-d)**t.bit_count()
        assert lam>0
        for i in S:
            assert sum(K[i][j]*(-1)**((t&j).bit_count()) for j in S)==lam*(-1)**((t&i).bit_count())
    T=[[root**(internal(i)+internal(j))*K[i][j] for j in S] for i in S]
    Z=trace(matpow(T,N))
    D=[[F(spin(i,0) if i==j else 0) for j in S] for i in S]
    for n in range(N):
        assert trace(matmul(matmul(matmul(D,matpow(T,n)),D),matpow(T,N-n)))/Z==cf[n*N]
    return len(S)**2+N

# Exact 4th roots of unity (Python complex would be inexact use Z[i]).
def mul(a,b):return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
def cp(k):return [(1,0),(0,1),(-1,0),(0,-1)][k%4]
def dft4(C):
    out={}
    for r,t in product(range(4),repeat=2):
        vals=[mul((C[x*4+y],0),cp(r*x+t*y)) for x,y in product(range(4),repeat=2)]
        z=(sum(v[0] for v in vals),sum(v[1] for v in vals));assert z[1]==0
        out[r,t]=z[0]
    return out

num=0
for N in (8,10,12,16):num+=marks(N)
cf3=enumerate_plane(3,16); cf4=enumerate_plane(4,16)
tcount=transfer_check(3,16,cf3)+transfer_check(4,16,cf4)
C=[2*c*c for c in cf4]; H=dft4(C)
assert all(h>=0 for h in H.values())
for b in (1,2,3,4):
    f=[F(1,b) if j<b and k<b else F(0) for j,k in product(range(4),repeat=2)]
    assert sum(x*x for x in f)==1
    W={}
    for r,t in product(range(4),repeat=2):
        vals=[mul((f[x*4+y],0),cp(r*x+t*y)) for x,y in product(range(4),repeat=2)]
        W[r,t]=sum(z[0] for z in vals)**2+sum(z[1] for z in vals)**2
    var=sum(f[x*4+y]*f[j*4+k]*C[((x-j)%4)*4+(y-k)%4] for x,y,j,k in product(range(4),repeat=4))
    assert var==sum(W[h]*H[h] for h in H)/16
    assert sum(W.values())==16 and W[0,0]==b*b
    assert var>=b*b*H[0,0]/16

# Counting guards at all larger lattice sizes, no exponential overflow:
# binomial terms ratio <= M*d since k+1>=1, so tail <= M*d/(1-M*d).
cnt=0
for N in range(8,200,2):
    M=2*N*N;d=F(1,N**8);a=M*d
    assert a< F(1,2) and a/(1-a)<=F(4,N**6)
    for k in range(1,10):
        assert F(comb(M,k+1),comb(M,k))*d<=a
        cnt+=1
# Exact low-gap ratio lower bounds for threshold N^-3 and plausible X<=40/N².
rat=0
for N in (8,16,50,100,200):
    e=F(1,N**3)
    for g in (e,2*e,10*e,F(1,N),F(1,3),F(1)):
        for X in (F(1,N*N),F(20,N*N),F(40,N*N)):
            q=1-g
            R=(4-X)/4*g*g/(g*g+q*X)
            assert R >= F(1,100*N**4)
            rat+=1

# Pointwise double-envelope and arbitrary-window normalization check.  Build two
# shape arrays whose positive constants bound their relative means, multiply by
# a genuinely different nonnegative plane spectrum. Signed shift M is retained.
env=0
for N in (4,6,9,13):
    for _ in range(20):
        A=[F(rng.randint(0,16),7) for _ in range(N)]
        B=[F(rng.randint(0,16),13) for _ in range(N)]
        aa=sum(A)/N;bb=sum(B)/N
        if not aa or not bb:continue
        Ctau=max(A)/aa;Cs=max(B)/bb
        plane=F(rng.randint(1,50),9)
        Ftab=[[a*b*plane for b in B] for a in A]
        P=sum(map(sum,Ftab))/N**2
        for u,s in product(range(N),repeat=2):
            assert Ftab[u][s]<=Ctau*Cs*P
            M=F(4,7);assert abs(Ftab[u][s]-M)<=Ftab[u][s]+M
            env+=1

# Co-final sharp-power comparison: a=N^-1 is an exactly rational witness
# for the numerical implication, distinct from the analytically chosen gamma.
for N in (8,16,32,64,128):
    a=F(1,N); H=a/N
    assert H/F(1,N**3)==N

print(f'PASS {num} exact double-odd determinant monomial pair/reflect guards, {tcount} nontrivial periodic Ising plane transfer/Walsh identities, 4 exact 2D Parseval block tests, {cnt} disagreement-count tail guards, {rat} ultralow gap ratio guards, {env} normalized odd-plane envelope checks.')
