from fractions import Fraction as F
from itertools import product
from math import ceil

case_count=0
for m in range(2,9):
    N=1<<m
    full=N-1
    eps=F(1,7)
    def char(a,s): return (-1)**((a&s).bit_count())
    p=[(1+eps*char(full,s))/N for s in range(N)]
    assert min(p)>0 and sum(p)==1
    mom={a:sum(w*char(a,s) for s,w in enumerate(p)) for a in range(N)}
    assert mom[0]==1 and mom[full]==eps
    assert all(mom[a]==0 for a in range(1,full))
    for a,b in product(range(N),repeat=2):
        if a&b or not a or not b: continue
        c=mom[a|b]-mom[a]*mom[b]
        assert c==(eps if a|b==full else 0)
        if c:
            assert any(bool(a&(1<<i))!=bool(a&(1<<(i+1))) for i in range(m-1))
        case_count+=1
    # Full finite nilpotent exp expectation and its log.
    P={a:v for a,v in mom.items() if v}
    Z1={a:v for a,v in P.items() if a}
    square={a|b:v*w for a,v in Z1.items() for b,w in Z1.items() if not a&b}
    assert not square and Z1=={full:eps}

covers=0
for B,m,D in product(range(1,5),range(2,12),range(1,25)):
    span=(m-1)*D
    k=(span+1+2*B)//(2*B+1)
    centers=[B+j*(2*B+1) for j in range(k)]
    assert all(any(abs(i*D-x)<=B for x in centers) for i in range(m))
    assert all(b-a<=2*B+1 for a,b in zip(centers,centers[1:]))
    assert span+1<=k*(2*B+1)
    covers+=1

# Exact rational growth: compact native cover c, fixed m and physical
# bilinear tag radius 1/2, xi=w=log2, parity epsilon=2^(-D)/2.
B=1;m=6
prev=0
for D in [3,6,12,24,48]:
    c=ceil(((m-1)*D+1)/(2*B+1))
    val=F(1,2)**(m+D+1)*2**c
    assert val>prev
    prev=val
assert prev>100

# Exact quaternion central commutator in actual SU2 geometry.
def mul(a,b):
    x,y,z,w=a;t,u,v,s=b
    return (x*t-y*u-z*v-w*s,x*u+y*t+z*s-w*v,x*v-y*s+z*t+w*u,x*s+y*v-z*u+w*t)
def inv(a):return(a[0],-a[1],-a[2],-a[3])
i=(0,1,0,0);j=(0,0,1,0)
q=mul(mul(i,j),mul(inv(i),inv(j)))
assert q==(-1,0,0,0) and 1-q[0]==2
# Finite abstract rarity control, not actual mu: independent Bernoulli flags,
# nested line test functions. Simultaneous all-one field makes every sup one.
for n in [4,8,16,32]:
    pi=F(1,10000)
    expectation=sum((2*pi)**k for k in range(1,n//2+1))
    assert expectation<=2*pi/(1-2*pi)
    assert n//2==sum(1 for k in range(1,n//2+1))
print(f'PASS: {case_count} disjoint parity covariance controls, 7 exact complete nilpotent cumulants, {covers} native line cover controls, 5 exact divergence checks, SU2 commutator and 4 rarity/sup controls')
