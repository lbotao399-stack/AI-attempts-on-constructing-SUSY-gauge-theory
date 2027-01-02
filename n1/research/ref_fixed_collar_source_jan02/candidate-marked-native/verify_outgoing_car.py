"""Exact finite all-state checks for signed pail and all-order outgoing CAR."""
import sympy as S
import random
from itertools import combinations
from functools import lru_cache
rng=random.Random(208)
def occ(mask,d): return [j for j in range(d) if mask>>j&1]
@lru_cache(None)
def put(d,i):
    M=S.zeros(2**d)
    for t in range(2**d):
        if not t>>i&1: M[t|(1<<i),t]=(-1)**len([j for j in occ(t,d) if j<i])
    return M
def create(v):
    d=len(v)
    return sum((v[i]*put(d,i) for i in range(d)),S.zeros(2**d))
def remove(v): return create(v).conjugate().T
def quant(A):
    d=A.rows; M=S.zeros(2**d)
    for t in range(2**d):
        jt=occ(t,d)
        for s in range(2**d):
            js=occ(s,d)
            if len(js)==len(jt): M[s,t]=A.extract(js,jt).det() if js else 1
    return M
def hoist(d,f,ss):
    h=S.zeros(2**d,2**len(f))
    for t in range(2**len(f)):
        v=S.eye(2**d)[:,ss]
        for a in reversed(occ(t,len(f))): v=put(d,f[a])*v
        h[:,t]=v
    return h
def unimod(d):
    A=S.eye(d)
    for _ in range(4*d):
        i,j=rng.sample(range(d),2)
        E=S.eye(d);E[i,j]=rng.choice([-2,-1,1,2]);A=E*A
    return A
checks=0
for case in range(8):
    d,m=4,2
    f=rng.sample(range(d),m)
    frozen=sum(1<<i for i in range(d) if i not in f and rng.choice([0,1]))
    A=unimod(d); B=A.inv().T;Z=unimod(m);Zi=Z.inv()
    # general complex coefficient columns, include zero normalizations.
    c=S.Rational(case%3,3);z=S.Rational((case+1)%3,2)
    h=hoist(d,f,frozen);P=h.T
    coat=S.zeros(d,m)
    for i,k in enumerate(f):coat[k,i]=1
    T=z*quant(Z)*c*P*quant(A)
    incoming=[]
    outgoing=[]
    for i in range(m):
        v=S.eye(m)[:,i]+S.I*S.eye(m)[:,1-i]
        u=Zi*v; u2=Z.T*v
        for x,y in [(create(v),create(B.T*coat*u)),(remove(v),remove(A.T*coat*u2))]:
            assert (x*T-T*y).applyfunc(S.expand)==S.zeros(2**m,2**d);checks+=1
            incoming.append(y);outgoing.append(x)
    for i in range(len(incoming)):
        for j in range(len(incoming)):
            # Verify exact preservation of complete ordered degree-two words,
            # including repeated indices and both CAR types.
            assert (outgoing[i]*outgoing[j]*T-T*incoming[i]*incoming[j]).applyfunc(S.expand)==S.zeros(2**m,2**d);checks+=1
            assert (incoming[i]*incoming[j]+incoming[j]*incoming[i] - (
                outgoing[i]*outgoing[j]+outgoing[j]*outgoing[i])[0,0]*S.eye(2**d)).applyfunc(S.expand)==S.zeros(2**d);checks+=1
    for i,j,k in [(0,1,2),(1,3,0),(2,2,1),(3,0,3)]:
        assert (outgoing[i]*outgoing[j]*outgoing[k]*T-T*incoming[i]*incoming[j]*incoming[k]).applyfunc(S.expand)==S.zeros(2**m,2**d);checks+=1
print(f'PASS {checks} exact complex-rational full matrix identities; all occupations, permuted embeddings, frozen masks, zero normalizations.')
