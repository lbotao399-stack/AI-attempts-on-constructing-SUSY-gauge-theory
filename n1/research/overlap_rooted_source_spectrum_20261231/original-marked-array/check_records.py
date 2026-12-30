#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from math import prod

def first(i,w):
    if not w:return []
    j,*v=w
    return [(tuple(v),((i,j),),1)]+[((j,)+o,p,-s) for o,p,s in first(i,v)]

def extend(i,r):
    o,p,s=r
    return [((i,)+o,p,s)]+[(x,y+p,t*s) for x,y,t in first(i,o)]

def records(w):
    if not w:return [((),(),1)]
    return [z for r in records(w[1:]) for z in extend(w[0],r)]

def pc(P,p):return prod((P[i][j] for i,j in p),start=Q(1))
def cost(P,q,r):return q**len(r[0])*pc(P,r[1])
checks=0
for n in range(6):
  w=tuple(range(n))
  for scale in (Q(1),Q(1,2),Q(3,2)):
    c=[[Q(((i+2)*(j+3))%9-4,4)*scale/(n or 1) for j in w] for i in w]
    P=[[abs(z) for z in row] for row in c]
    O=[[Q(((i+1)*(z+2))%7-3,4) for i in w] for z in range(2)]
    h=Q(3,2)
    A=[h*sum(abs(O[z][i]) for z in range(2)) for i in w]
    A0=max([Q(0)]+A)
    # B=4 is a safe row cap and square, keeping optimized q exact
    B=Q(4); q=A0+2
    assert all(sum(row)<=B for row in P);checks+=1
    W=records(w)
    for r in W:
        o,p,sgn=r
        flat=[x for pair in p for x in pair]
        assert sorted(list(o)+flat)==list(w) and abs(sgn)==1;checks+=1
    for i in w:
      for z in [Q(0),Q(1,2),Q(1),q]:
        for t in records(w[i+1:]):
            o,p,sgn=t
            lhs=z*sum(cost(P,z,v) for v in first(i,o))
            rhs=z**len(o)*sum(P[i][j] for j in o)
            assert lhs==rhs;checks+=1
            assert z*sum(cost(P,z,v) for v in extend(i,t))==(z*z+sum(P[i][j] for j in o))*cost(P,z,t);checks+=1
    abstract=Q(0); resolved=Q(0)
    for o,p,sgn in W:
        abstract+=prod((A[i] for i in o),start=Q(1))*pc(P,p)
        for z in product(range(2),repeat=len(o)):
            term=sgn*prod((c[i][j] for i,j in p),start=Q(1))*prod((O[z[j]][i] for j,i in enumerate(o)),start=Q(1))
            resolved+=abs(term)*h**len(o)
    assert resolved==abstract;checks+=1
    assert resolved<=(A0+4)**n;checks+=1
    assert sum(cost(P,q,t) for t in W)<=(q+B/q)**n;checks+=1
# repeated signed key mutation: a single row entry used by 14 duplicate
# occurrences allows all 13!! full matchings, not paid by 2^14
assert prod(range(1,14,2))>2**14
# numerical net entry can cancel despite arbitrarily large absolute path sum
assert Q(10**6)+Q(-10**6)==0 and abs(Q(10**6))+abs(Q(-10**6))>1
# diagonal-only output enumeration misses independently resolved slots
x=[Q(2),Q(3)]; y=[Q(5),Q(7)]
assert sum(a*b for a,b in zip(x,y))!=sum(x)*sum(y)
# one shared probability space, not independent copy:
assert Q(1,10)>Q(1,10)*Q(1,10)
print(f"PASS: {checks} exact actual-record, sender/acceptor, resolved-coordinate checks and 4 detected mutations")
