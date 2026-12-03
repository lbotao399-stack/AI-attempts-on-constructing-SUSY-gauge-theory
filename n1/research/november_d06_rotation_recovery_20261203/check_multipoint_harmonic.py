"""Exact rank-1 through rank-4 projector of the proper signed permutation
group in four dimensions. Finite tensor identities only, not gauge integration."""
from itertools import product, permutations
from collections import Counter
from fractions import Fraction
from random import Random

def sgn(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))

group=[(p,e) for p in permutations(range(4)) for e in product((-1,1),repeat=4)
       if sgn(p)*e[0]*e[1]*e[2]*e[3]==1]
assert len(group)==192

def times(v):
    q=1
    for x in v:q*=x
    return q

def pair(t):
    a,b,c,d=t
    return (int(a==b and c==d),int(a==c and b==d),int(a==d and b==c))

def eps(t):
    return sgn(t) if len(set(t))==4 else 0

def sixT(t):
    return 6*int(len(set(t))==1)-sum(pair(t))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def rank_check(r):
    ts=list(product(range(4),repeat=r))
    count=0
    for t in ts:
        got=Counter()
        for p,e in group:
            got[tuple(p[i] for i in t)]+=times(e[i] for i in t)
        for u in ts:
            v=got[u]
            if r%2:
                assert v==0
            elif r==2:
                assert 4*v == 192*int(t[0]==t[1] and u[0]==u[1])
            else:
                pt,pu=pair(t),pair(u)
                target72=6*dot(pt,pu)-sum(pt)*sum(pu)+3*eps(t)*eps(u)+sixT(t)*sixT(u)
                assert 72*v==192*target72
            count+=1
    return count

ts=list(product(range(4),repeat=4))
assert sum(sixT(t)**2 for t in ts)==72
assert all(sum(sixT(t)*pair(t)[i] for t in ts)==0 for i in range(3))
assert sum(sixT(t)*eps(t) for t in ts)==0
assert all(sum(sixT((i,i,j,k)) for i in range(4))==0 for j,k in product(range(4),repeat=2))

Q=((Fraction(3,5),Fraction(-4,5),0,0),
   (Fraction(4,5),Fraction(3,5),0,0),
   (0,0,1,0),(0,0,0,1))
assert all(dot(Q[i],Q[j])==int(i==j) for i,j in product(range(4),repeat=2))
def eval_project72(A,u):
    pu=pair(u)
    return sum(A[t]*(6*dot(pair(t),pu)-sum(pair(t))*sum(pu)+3*eps(t)*eps(u)+sixT(t)*sixT(u)) for t in ts)
rng=Random(300)
mixed=0
for _ in range(24):
    t=tuple(rng.randrange(4) for _ in range(4))
    delta={u:times(Q[u[i]][t[i]] for i in range(4))-int(u==t) for u in ts}
    contraction=sum(delta[u]*sixT(u) for u in ts)
    for u in ts:
        assert eval_project72(delta,u)==contraction*sixT(u)
        mixed+=1
print("group",len(group),"rank projectors",[rank_check(r) for r in (1,2,3,4)],"mixed rational rotation",mixed)
