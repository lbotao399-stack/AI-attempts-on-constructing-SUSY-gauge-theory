from fractions import Fraction as F
from itertools import product
from random import Random
from math import factorial

def mulq(a,b):
    x,y,z,w=a; t,u,v,s=b
    return (x*t-y*u-z*v-w*s,x*u+y*t+z*s-w*v,x*v-y*s+z*t+w*u,x*s+y*v-z*u+w*t)
def inv(a): return (a[0],-a[1],-a[2],-a[3])
i=(0,1,0,0); j=(0,0,1,0)
assert mulq(mulq(i,j),mulq(inv(i),inv(j)))==(-1,0,0,0)
for n in [3,4,5,7]:
    cnt={}
    for x in product(range(n),repeat=4):
        shift=lambda a: tuple((t+int(k==a))%n for k,t in enumerate(x))
        for b in [(x,0),(shift(0),1),(shift(1),0),(x,1)]:
            cnt[b]=cnt.get(b,0)+1
    assert len(cnt)==2*n**4 and set(cnt.values())=={2}

# Exact signed exterior algebra, positive finite law.
def add(a,b):
    c=a.copy()
    for k,v in b.items(): c[k]=c.get(k,0)+v
    return {k:v for k,v in c.items() if v}
def scale(a,c): return {k:c*v for k,v in a.items() if c*v}
def mul(a,b):
    c={}
    for x,v in a.items():
        for y,w in b.items():
            if x&y: continue
            s=sum(((y&((1<<i)-1)).bit_count()) for i in range(x.bit_length()) if (x>>i)&1)
            z=x|y
            c[z]=c.get(z,0)+(-1)**s*v*w
    return {k:v for k,v in c.items() if v}

def exp(a,m):
    y={0:F(1)}; p=y
    for k in range(1,m+1):
        p=scale(mul(p,a),F(1,k)); y=add(y,p)
    return y
def log(a,m):
    z=add(a,{0:F(-1)}); p={0:F(1)}; y={}
    for k in range(1,m+1):
        p=mul(p,z); y=add(y,scale(p,F((-1)**(k-1),k)))
    return y

def haf(I,r):
    if not I:return F(1)
    i,*J=I
    return sum(r[min(i,j),max(i,j)]*haf([k for k in J if k!=j],r) for j in J)

def S(m,k):
    if m==0:return int(k==0)
    if k<1:return 0
    return S(m-1,k-1)+k*S(m-1,k)

rng=Random(7341)
for m in range(1,5):
    n=2*m
    H=sum(S(m,k)*factorial(k-1) for k in range(1,m+1))
    for _ in range(24):
        # Envelope rational q^distance, q=1/2, actual pair weights bounded by 1.
        pos=[rng.randrange(8) for _ in range(n)]
        r={(i,j):F(1,2)**abs(pos[i]-pos[j]) for i in range(n) for j in range(i+1,n)}
        laws=[]
        for z in range(3):
            E={(1<<i)|(1<<j):u*F(rng.randrange(-5,6),5) for (i,j),u in r.items()}
            laws.append(exp(E,m))
        avg={}
        for a,w in zip(laws,[F(1,6),F(2,6),F(3,6)]):avg=add(avg,scale(a,w))
        val=log(avg,m).get((1<<n)-1,F(0))
        assert abs(val)<=H*haf(list(range(n)),r)
print('PASS: exact SU2 dense commutator, 4 torus incidence checks, 96 positive-law signed exterior matching coefficient bounds')
