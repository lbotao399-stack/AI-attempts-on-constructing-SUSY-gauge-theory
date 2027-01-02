"""Exact finite exterior regular-restore and finite support/count checks."""
from fractions import Fraction as Q
from random import Random
from itertools import combinations,product
rng=Random(212027)
KMAX=5
one={(0,0):Q(1)}
def add(a,b):
    out=dict(a)
    for k,v in b.items():out[k]=out.get(k,Q(0))+v
    return {k:v for k,v in out.items() if v}
def scale(a,c):return {k:v*c for k,v in a.items() if v*c}
def mul(a,b):
    out={}
    for (d,m),a0 in a.items():
        for (e,n),b0 in b.items():
            if d+e>KMAX or m&n:continue
            inv=sum((n&((1<<i)-1)).bit_count() for i in range(6) if (m>>i)&1)
            key=(d+e,m|n);out[key]=out.get(key,Q(0))+a0*b0*(-1)**inv
    return {k:v for k,v in out.items() if v}
def exp(a):
    out=one;p=one
    for k in range(1,KMAX+1):
        p=scale(mul(p,a),Q(1,k));out=add(out,p)
    return out
def log(a):
    u=add(a,scale(one,-1));p=one;out={}
    for k in range(1,KMAX+1):
        p=mul(p,u);out=add(out,scale(p,Q((-1)**(k-1),k)))
    return out
def gas(xs,aa,D):
    ids=[i for i,X in enumerate(xs) if not X&D];out={}
    for r in range(len(ids)+1):
        for J in combinations(ids,r):
            if any(xs[i]&xs[j] for i,j in combinations(J,2)):continue
            p=one
            for i in J:p=mul(p,aa[i])
            out=add(out,p)
    return out
for _ in range(80):
    n=rng.randrange(2,6)
    xs=[set(rng.sample(range(5),rng.randrange(1,3))) for i in range(n)]
    aa=[{(1,0):Q(rng.randrange(-3,4),9),(1,(1<<i)|(1<<j)):Q(rng.randrange(-3,4),11)} for i,j in [rng.sample(range(6),2) for k in range(n)]]
    DK=set(rng.sample(range(5),rng.randrange(3)))
    DS=set(rng.sample(range(5),rng.randrange(1,4)))
    R=gas(xs,aa,set());RK=gas(xs,aa,DK);RKS=gas(xs,aa,DK|DS)
    L=log(R);LK=log(RK);LKS=log(RKS)
    old=add(LK,scale(L,-1));new=add(LKS,scale(LK,-1))
    assert mul(R,mul(exp(old),exp(new)))==RKS
    assert add(old,new)==add(LKS,scale(L,-1))
    odd={(0,1):Q(1),(0,4):Q(-2)}
    assert mul(odd,exp(new))==mul(exp(new),odd)
print('PASS 80 exact truncated rational exterior restore/inclusion-exclusion/odd-order checks')
# Positive optional subset / rooted tree bound check in simple scalar gas.
for _ in range(100):
    N=rng.randrange(1,8);sites=range(4);xs=[set(rng.sample(list(sites),rng.randrange(1,3))) for i in range(N)]
    D=set(rng.sample(list(sites),rng.randrange(1,3)));v=[Q(rng.randrange(1,4),100) for i in range(N)]
    cap=max(sum(v[i]*2**len(xs[i]) for i in range(N) if x in xs[i]) for x in sites)
    if cap>Q(1,4):continue
    total=Q(0)
    for bits in product((0,1),repeat=N):
        J={i for i,b in enumerate(bits) if b};seen=set();front=set(D)
        while True:
            new={i for i in J-seen if xs[i]&front}
            if not new:break
            seen|=new;front|=set.union(*(xs[i] for i in new))
        if seen==J:
            p=Q(1)
            for i in J:p*=v[i]
            total+=p
    # e^{cap*|D|} lower Taylor approximation is enough for these cases.
    a=cap*len(D)
    assert total<=1+a+a*a/2+a*a*a/6
print('PASS 100 finite rooted-attachment positive-dominance diagnostics')
# Connected traversal chunks on physical periodic lifts; each length L*b
# path projects inside a bounded box of b units independently of boundary.
for _ in range(150):
    L=rng.randrange(3,12); b=rng.randrange(2,9);M=15*L
    x=[rng.randrange(M) for j in range(4)];path=[tuple(x)]
    for k in range(rng.randrange(1,200)):
        i=rng.randrange(4);x=x[:];x[i]+=rng.choice((-1,1));path.append(tuple(x))
    chunk=L*b
    for j in range(0,len(path),chunk):
        P=[tuple(z//L for z in y) for y in path[j:j+chunk+1]]
        assert all(max(p[i] for p in P)-min(p[i] for p in P)<=b+1 for i in range(4))
        # use lifted b-cube representatives, quotient can only identify
        balls={tuple(z//b for z in y) for y in P}
        assert len(balls)<=3**4
print('PASS 150 connected traversal chunk projection / bounded cover checks')
