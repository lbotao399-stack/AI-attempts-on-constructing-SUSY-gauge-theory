"""Exact finite scalar refresh algebra, support and Lipschitz checks.
No physical raw passing, numerical source, or probability is tested.
"""
from fractions import Fraction as Q
from random import Random
rng=Random(78154)
def C(v):return [v[2*k+1] for k in range(len(v)//2)]
def dist(n,x,y):return min((x-y)%n,(y-x)%n)
def mask(n,centers,K):
    return [max([max(Q(0),1-Q(max(0,dist(n,i,c)-K),K)) for c in centers]+[Q(0)]) for i in range(n)]
def smooth(v,K):
    n=len(v);return [sum(v[(i+j)%n] for j in range(-K,K+1))/(2*K+1) for i in range(n)]
def clip(v):return [max(Q(0),min(Q(1),x)) for x in v]
def lip(v):return max(abs(v[i]-v[(i+1)%len(v)]) for i in range(len(v)))
def dot(v,q):return sum(a*b for a,b in zip(v,q))

for trial in range(500):
    n=128;K=rng.randrange(2,5);B=3
    prevf=[Q(0)]*n
    # Start from zero baseline, which is a legal coherent initial baseline.
    I=[Q(0)]*n;b=[Q(0)]*n;events=[];lhs=rhs=Q(0)
    prevR=None;prevq=None
    for j in range(5):
        # Arbitrary true scalar profile with the prescribed Lipschitz bound.
        f=mask(n,[rng.randrange(n) for _ in range(rng.randrange(1,5))],K)
        D=[x-y for x,y in zip(f,prevf)]
        # Toy current obstruction may be any subset on which D+arrival vanishes.
        eligible=[k for k in range(n) if f[k]==I[k]]
        cur=rng.sample(eligible,min(len(eligible),rng.randrange(5)))
        nex=[rng.randrange(n) for _ in range(rng.randrange(6))]
        events=[(age+1,c) for age,c in events]+[(0,c) for c in set(cur+nex)]
        chi=mask(n,[c for age,c in events if age<=B],K)
        a=mask(n,cur+nex,K)
        delta=[x-y for x,y in zip(I,b)]
        J=clip([x+y for x,y in zip(b,smooth([x*y for x,y in zip(chi,delta)],K))])
        Ip=[a_i*f_i+(1-a_i)*J_i for a_i,f_i,J_i in zip(a,f,J)]
        G=[x-y for x,y in zip(Ip,I)]
        R=[x-y for x,y in zip(f,Ip)]
        F=[x-y for x,y in zip(f,I)]
        assert F==[g+r for g,r in zip(G,R)]
        assert all(G[k]==0 for k in cur) and all(R[k]==0 for k in nex)
        assert all(0<=v<=1 for v in Ip)
        assert lip(Ip)<=Q(4,K) and lip(R)<=Q(5,K)
        # I'−b support inside radius 3K from genuine live centers.
        for k,v in enumerate(Ip):
            if v!=b[k]:
                assert any(age<=B and dist(n,k,c)<=3*K for age,c in events)
        q=[rng.randrange(-10,11) for _ in range(n)]
        lhs+=dot(D,q);rhs+=dot(G,q)
        if prevR is not None:rhs+=dot(prevR,prevq)-dot(C(prevR),q)
        prevR=R;prevq=q
        if j==4:rhs+=dot(R,q);break
        prevf=C(f);I=C(Ip);b=C(b)
        events=[(age,c//2) for age,c in events if age<=B]
        n//=2
    assert lhs==rhs
print("PASS 500 exact scalar refresh ledgers, obstruction zeros, local support and Lipschitz bounds.")
print("No interacting thermal source, rank coverage, or actual gauge geometry tested.")
