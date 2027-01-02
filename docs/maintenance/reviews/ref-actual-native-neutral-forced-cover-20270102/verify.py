from fractions import Fraction as F
from itertools import combinations
from random import Random
r=Random(42)
def parts(A,n,R):
    rem=set(A); out=[]
    dist=lambda x,y:min((x-y)%n,(y-x)%n)
    while rem:
        C={min(rem)}
        while True:
            D=C|{x for x in rem if any(dist(x,y)<=2*R for y in C)}
            if D==C:break
            C=D
        out.append(frozenset(C)); rem-=C
    return out
def tile(C,n,R):return frozenset(x for x in range(n) if any(min((x-y)%n,(y-x)%n)<=R for y in C))
def prod(xs):
    z=F(1)
    for x in xs:z*=x
    return z
def legal(keys,A):
    return frozenset().union(*(D for q,X,D in keys))==A and all(not X&W for (_,X,_),(_,W,_) in combinations(keys,2))
checks=0
for n in (9,13,17):
  for _ in range(90):
    R=1
    A=frozenset(x for x in range(n) if r.randrange(5)==0)
    CS=parts(A,n,R); TS={C:tile(C,n,R) for C in CS}
    ms={C:F(r.randrange(4),3) for C in CS}
    o=r.randrange(n); Y=frozenset((o+j)%n for j in range(-r.randrange(3),r.randrange(3)+1))
    mH=F(r.randrange(-4,5),7)
    marks=[]
    for k in range(1,len(A)+1):
      for seq in combinations(A,k):
        D=frozenset(seq)
        if not Y&D:continue
        cd=parts(D,n,R)
        if not all(tile(C,n,R)&Y for C in cd):continue
        X=Y.union(*(tile(C,n,R) for C in cd))
        marks.append(((o,X,D),mH*prod(ms.get(C,F(7,11)) for C in cd)))
    old=[]
    for k in range(1,len(A)+1):
      for seq in combinations(A,k):
        C=frozenset(seq)
        if len(parts(C,n,R))!=1:continue
        T=tile(C,n,R)
        if T&A!=C:continue
        for q in T:old.append(((q,T,C),ms.get(C,F(7,11))/len(T)))
    def covers(remaining,used):
      if not remaining:yield ()
      else:
        x=min(remaining)
        for key,val in old:
          q,X,C=key
          if x in C and C<=remaining and not X&used:
            for rest in covers(remaining-C,used|X):yield ((key,val),)+rest
    got=F(0)
    for key,v in marks:
      q,X,D=key
      if X&A!=D:continue
      for choices in covers(A-D,X):
        assert legal([key]+[k for k,_ in choices],A)
        got+=v*prod(w for k,w in choices)
    assert got==(mH*prod(ms.values()) if Y&A else 0),(n,A,Y,got)
    checks+=1
print("PASS",checks,"exact rational one-root forced-cover identities with all candidate local components and zero mints")
