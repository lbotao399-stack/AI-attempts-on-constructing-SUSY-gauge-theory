"""Deterministic checks of exact cutoff identities and local lifted SU2 axial bounds.
Finite diagnostics only: no actual physical selected history or Lean replay.
"""
from fractions import Fraction as F
import itertools, math, random
rng=random.Random(20270102)
def chi(x):
    return F(1) if x<=1 else F(0) if x>=4 else (4-x)/3
def profile(a,r): return chi((r/a)**2)
hard=0
for _ in range(1000):
    a=F(rng.randint(1,100),37)
    r=F(rng.randint(0,700),37)
    broad=profile(a,r); h=profile(2*a,r)
    assert broad*h==broad and 0<=h<=1
    hard+=1

def plus(x,i,s): return tuple(v+(s if j==i else 0) for j,v in enumerate(x))
def norm(q): return math.sqrt(sum(v*v for v in q))
def mul(q,r):
    a,b,c,d=q; e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q): return (q[0], -q[1], -q[2], -q[3])
one=(1.,0.,0.,0.)
zero=(0,0,0,0)
def randq():
    q=tuple(rng.gauss(0,1) for _ in range(4)); n=norm(q)
    return tuple(v/n for v in q)
def chord(q,r=one):return norm(tuple(a-b for a,b in zip(q,r)))
def route(x):
    return [(i,1 if t>0 else -1) for i,t in enumerate(x) for _ in range(abs(t))]
def axialtest(H):
    links={}
    def step(x,ds):
        i,s=ds; y=plus(x,i,s)
        k=(x if s>0 else y,i)
        if k not in links: links[k]=randq()
        u=links[k]
        return y,u if s>0 else inv(u)
    def transport(x,seq):
        p=one
        for d in seq:
            x,q=step(x,d);p=mul(p,q)
        return x,p
    x=tuple(rng.randint(-H,H) for _ in range(4))
    i=rng.randrange(4)
    s=1 if x[i]<H else -1
    y=plus(x,i,s)
    original=route(x)+[(i,s)]
    _,p=transport(zero,original)
    _,q=transport(zero,route(y))
    # Exact signed word commutations to canonical axis order and cancellation.
    seq=original[:]; cost=0.; swaps=0
    for k in range(len(seq)-1,0,-1):
        if seq[k-1][0]<=seq[k][0]:break
        t,_=transport(zero,seq[:k-1])
        t1,u=transport(t,seq[k-1:k+1])
        t2,v=transport(t,seq[k-1:k+1][::-1])
        assert t1==t2
        cost+=chord(u,v);swaps+=1
        seq[k-1],seq[k]=seq[k],seq[k-1]
    j=0
    while j+1<len(seq):
        if seq[j][0]==seq[j+1][0] and seq[j][1]==-seq[j+1][1]:
            del seq[j:j+2]
        else:j+=1
    assert seq==route(y)
    assert swaps<=64*(H+1)**2 and chord(p,q)<=cost+1e-12
    ang=2*math.asin(min(1,chord(p,q)/2))
    assert ang<=math.pi*chord(p,q)/2+1e-12
for k in range(800):axialtest(1+k%6)
# Rotation invariance of full mean profile and exact subset product identity.
for _ in range(1000):
    q=randq(); m=(0.,rng.gauss(0,1),rng.gauss(0,1),rng.gauss(0,1))
    mr=mul(mul(q,m),inv(q))
    assert abs(norm(m)-norm(mr))<1e-12
    p=rng.random(); beta=rng.uniform(.1,3)
    factors=[math.exp(-beta*p*x*x/2)-1 for x in m[1:]]
    sumsub=sum(math.prod(factors[i] for i in ids) for k in range(1,4) for ids in itertools.combinations(range(3),k))
    assert abs(sumsub-(math.exp(-beta*p*norm(m)**2/2)-1))<1e-12
print('PASS', hard, 'exact hard/broad factors; 800 lifted SU2 axial word fillings; 1000 complete color-Mayer tests')
