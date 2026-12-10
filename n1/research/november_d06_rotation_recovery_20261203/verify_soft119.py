"""R119 exact finite algebra fixtures only; no Wilson spectral measurement.
Multiband complex-character algebra over F65537 (primitive 128th root); a
separate real/arithmetic-modulus clock check uses Q(i), exact thermal weights.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from sympy import Matrix
p=65537
N=128
omega=pow(3,65536//N,p)
inv=lambda x:pow(x%p,-1,p)
assert pow(omega,N,p)==1 and pow(omega,N//2,p)!=1
cnt=Counter()
tone=lambda j:[pow(omega,(j*t)%N,p) for t in range(N)]
X=[tone(j) for j in range(N)]
d=lambda i,j:min((i-j)%N,(j-i)%N)
DF=lambda v:[sum(a*b for a,b in zip(v,X[-j%N]))*inv(N)%p for j in range(N)]
iDF=lambda v:[sum(a*b for a,b in zip(v,X[t]))%p for t in range(N)]
# One projector, simultaneous shifted two-bin carriers and selected transverse centers.
centers=(0,8,-8,16,-16,22,-22,9,-9)
l=2
def symbolic(j):
    def m(c):
        z=d(j,c)
        return F(1) if z<=l else F(2*l-z,l) if z<2*l else F(0)
    return F(1)-prod(1-m(c) for c in centers)
tt=[symbolic(j) for j in range(N)]
T=[t.numerator*inv(t.denominator)%p for t in tt]
B=[j for j in range(N) if min(d(j,c) for c in centers)<=l]
K=[j for j in range(N) if T[j]]
assert all(tt[j]==1 for j in B) and all(0<=z<=1 for z in tt)
E=[1 if d(t,0)<=1 else 3*inv(4)%p if d(t,0)==2 else inv(4) if d(t,0)==3 else 0 for t in range(N)]
assert any(x*x%p != x for x in E)   # Not an idempotent mask
Ehat=DF(E)
S=Matrix([[int(i==j)-T[i]*Ehat[(i-j)%N]%p for j in K] for i in K]).inv_mod(p)
def project(v):
    vf=DF(v)
    zK=S*Matrix([T[j]*vf[j]%p for j in K])
    zh=[0]*N
    for i,z in zip(K,zK):zh[i]=int(z)%p
    out=[z*(1-e)%p for z,e in zip(iDF(zh),E)]
    return out,zh
def rev(v):return [v[-t%N] for t in range(N)]
examples=[X[j] for j in centers]+[[(x**4+19*x**2+10)%p for x in range(N)]]
for j,v in enumerate(examples):
    out,zh=project(v); vf=DF(v); of=DF(out)
    assert rev(out)==project(rev(v))[0] and all(not out[t] for t in [0,1,N-1])
    for k in B:assert vf[k]==of[k];cnt['multiband exact rows']+=1
    for k in range(N):
        assert zh[k]==(T[k]*(vf[k]+sum(Ehat[(k-z)%N]*zh[z] for z in K)))%p
        cnt['two-sided resolvent equations']+=1
    if j in (1,2,3,4):
        assert of[0]==0
        # Exact low-high split (finite algebra, NOT an exponential estimate in Fp).
        lo=[k for k in K if d(k,0)<=4];hi=[k for k in K if k not in lo]
        for k in lo:
            lhs=zh[k]-T[k]*sum(Ehat[(k-z)%N]*zh[z] for z in lo)
            rhs=T[k]*sum(Ehat[(k-z)%N]*zh[z] for z in hi)
            assert (lhs-rhs)%p==0;cnt['forced low-block identities']+=1
# Exact both arcs SBP with weight e^(+g t0) represented via q^(-t0).
for w in (8,-8,16,-16):
    for q,t0,ret in product((1,inv(2),2*inv(3)%p), (0,1), (False,True)):
        f=[(1-E[t])*pow(q,(N-t if ret else t)-t0,p)%p for t in range(N)]
        lhs=sum(x*y for x,y in zip(X[w],f))%p
        for j in range(7):
            rhs=sum(x*y for x,y in zip(X[w],f))%p
            assert rhs==lhs*pow((1-inv(pow(omega,w,p)))%p,j,p)%p
            f=[(f[t]-f[(t+1)%N])%p for t in range(N)]
            cnt['forward/return cyclic SBP']+=1
# All-Q and sole-original-Q redistribution check at nonsymmetric two-bin momenta.
base=[(t*t+13*t+7)%p for t in range(N)]; sep=[x if d(t,0)>1 else 0 for t,x in enumerate(base)]
for clk in range(4):
    orig=[sep if j==clk else base for j in range(4)]; pp=[project(x)[0] for x in orig]
    qq=[[(a-b)%p for a,b in zip(x,z)] for x,z in zip(orig,pp)]
    for mask in product((0,1),repeat=4):
        if sum(mask)==0:continue
        c=clk if any(mask[j] for j in range(4) if j!=clk) else (clk+1)%4
        arr=[qq[j] if mask[j] else pp[j] for j in range(4)]
        assert all(arr[c][t]==0 for t in (0,1,N-1))
        xy=[DF(a) for j,a in enumerate(arr) if j!=c]
        for ks in ((8,16,22),(7,15,21),(-8,16,0),(1,9,-22),(0,0,0)):
            assert all(k%N in B for k in ks)
            assert prod(a[k%N] for a,k in zip(xy,ks))%p==0
            cnt['genuine-frequency tensor routing']+=1
# A real upper bound, independent of mod-p arithmetic, evaluated exactly in Q(i).
def qi(rows):return (sum(a for a,b in rows),sum(b for a,b in rows))
def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
roots=((1,0),(0,1),(-1,0),(0,-1)); norm2=lambda z:z[0]**2+z[1]**2
n=32
m=[F(0) if min(t,n-t)<=3 else F(1,4) if min(t,n-t)==4 else F(3,4) if min(t,n-t)==5 else F(1) for t in range(n)]
for om,q,revflag,t0 in product((1,2,3),(F(1),F(7,8),F(1,2),F(1,64)),(False,True),(0,2)):
    g=[m[t]*q**((n-t if revflag else t)-t0) for t in range(n)]
    def Ft(v):return qi([(roots[(om*t)%4][0]*x,roots[(om*t)%4][1]*x) for t,x in enumerate(v)])
    val=Ft(g)
    coef=(1-roots[-om%4][0],-roots[-om%4][1])
    for j in range(9):
        assert Ft(g)==val and norm2(val)<=sum(abs(x) for x in g)**2
        cnt['rational thermal norm and both-arc SBP']+=1
        val=mul(val,coef);g=[g[t]-g[(t+1)%n] for t in range(n)]
print('PASS:',dict(cnt))
