from itertools import combinations
n=0
S=range(5)
allsets=[{i for i in S if bits>>i&1} for bits in range(1<<len(S))]
for A in allsets:
  for C in allsets:
    if not C<=A:continue
    for Qj in allsets:
      if A&Qj!=C&Qj:continue
      for Qo in allsets:
        assert A&(Qj|Qo)==(C&Qj)|(A&Qo)
        n+=1
from random import Random
rng=Random(20270102)
for m in range(1,8):
  owners=[frozenset((2*i,2*i+1)) for i in range(m)]
  for _ in range(30):
    u={k:rng.randrange(3) for k in range(2*m)}
    full=sorted(owners,key=lambda o:(u[min(o)],min(o)))
    for size in range(1,m+1):
      for ls in combinations(owners,size):
        cut=sorted(ls,key=lambda o:(u[min(o)],min(o)))
        for o in ls:
          j,j2=full.index(o),cut.index(o)
          for p in ls:
            i,i2=full.index(p),cut.index(p)
            assert (i<j)==(i2<j2)
            assert (i<j+1)==(i2<j2+1)
            n+=2
print('PASS',n,'exact split and hybrid endpoint checks')
