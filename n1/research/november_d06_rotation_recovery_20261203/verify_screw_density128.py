"""Exact SU(2) spin-label arithmetic and independent nonabelian physical-trace fixture (not a Wilson limit)."""
from itertools import permutations,product
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from hashlib import sha1
from math import factorial
here=Path(__file__).resolve().parent
for name,h in [('screw128.md','fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c'),('screw_density128.md','cfd2e8ce1e784267a3c4863f756fe414720a9cb5')]:
    b=(here/name).read_bytes();assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
# Directional tree on actual three-dimensional periodic cubic boxes.
for N in [4,6,8,12]:
    for i in range(3):
        j,k=[x for x in range(3) if x!=i];V=list(product(range(N),repeat=3));T={}
        for x in V:
            if not any(x):continue
            mu=k if x[k] else j if x[j] else i
            y=list(x);y[mu]-=1
            T[x]=(tuple(y),mu)
        assert len(T)==N**3-1 and sum(v[1]==i for v in T.values())==N-1
        for x in V:
            while x in T:x=T[x][0]
            assert x==(0,0,0)
# Exact finite physical gauge comparison incl nontrivial endpoint representations:
# three parallel oriented links x->y. Gauge-fix link zero; two free loops remain.
G=list(permutations(range(3)));m=len(G);e=G.index((0,1,2))
mo=[[G.index(tuple(a[b[i]] for i in range(3))) for b in G] for a in G]
iv=[next(j for j in range(m) if mo[i][j]==e) for i in range(m)]
def prodg(*x):
    z=e
    for t in x:z=mo[z][t]
    return z
chi=[sum(a[i]==i for i in range(3))-1 for a in G] # two-dimensional standard character
def kc(g,cut):return F(1) if cut else F(4+chi[g],4)
def trrep(a,b,f):
    if f==0:return 1
    return (chi[a]*chi[b]) if f==1 else (1+chi[a])*(1+chi[b])
def v(U):return 4+chi[prodg(U[1],iv[U[2]])]+chi[prodg(U[0],iv[U[1]])]
def dq(u,a,b):return prodg(iv[u],a,u,iv[b])
Ntest=0
for ca,cb in product([0,1],repeat=2):
 for f in range(3):
    phys=drop=chart=big=0
    for U in product(range(m),repeat=3):
     for a,b in product(range(m),repeat=2):
        q=dq(U[0],a,b)
        w=trrep(a,b,f)*v(U)*kc(dq(U[1],a,b),ca)*kc(dq(U[2],a,b),cb)
        phys+=w*kc(q,0);drop+=w*m*(q==e)
    for A,B in product(range(m),repeat=2):
        U=(e,A,B);big+=trrep(e,e,f)*v(U)*kc(e,ca)*kc(e,cb)
        for h in range(m):chart+=trrep(h,h,f)*v(U)*kc(dq(A,h,h),ca)*kc(dq(B,h,h),cb)
    assert 0<=phys/m**5<=drop/m**5==chart/m**3<=big/m**2
    Ntest+=1
# The exact SU(2) small-index dimensional charge used for a constrained free link.
for b in range(300):
    assert sum((n+1)**2 for n in range(b+1))<=(b+1)**3
# Exact arbitrary correlated subset roster; verifies the selection/union step without independence.
for n in (3,4,5,6):
    for ell in range(1,n+1):
        W=Counter()
        for word in product((0,1),repeat=n):
            W[word]=1+sum((a+2)*(b+1) for a,b in zip(word,word[1:]+word[:1]))
        r=sum(v for w,v in W.items() if sum(w)>=ell)
        from itertools import combinations
        u=sum(sum(v for w,v in W.items() if all(w[j] for j in S)) for S in combinations(range(n),ell))
        assert r<=u
print(f'PASS: 2 pins; 12 cubic directional spanning trees with exactly N-1 tested-direction tree links; {Ntest} exact S3 Gauss-projected / tree-dropped / chart / unrestricted trace sandwiches incl nontrivial Fock analogues; 300 SU(2) individual PW cut costs; correlated subset rosters.')
