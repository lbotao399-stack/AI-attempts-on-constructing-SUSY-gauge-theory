"""Finite exact same-root graph and canonical local copy identity diagnostics."""
from itertools import product
from math import factorial,prod
N=0;outside=0
for mult in product(range(4),repeat=3):
  copies=[(e,i) for e,n in enumerate(mult) for i in range(n)]
  # actual local root e, each separate copy may add a distinct full read
  for extras in product(range(3),repeat=len(copies)):
    S={q:{q[0],extras[j]} for j,q in enumerate(copies)}
    seen=set();parts=[]
    for q in copies:
      if q in seen:continue
      P={q}
      while True:
        T=P|{r for r in copies if any(S[r]&S[p] for p in P)}
        if T==P: break
        P=T
      seen|=P
      parts.append(P)
    for e,n in enumerate(mult):
      counts=[sum(q[0]==e for q in P) for P in parts]
      assert all(x in (0,n) for x in counts) and sum(counts)==n
    assert prod(factorial(sum(q[0]==e for q in P)) for P in parts for e in range(3))==prod(map(factorial,mult))
    N+=1
# The absolute role ordinal depends on outside multiplicity; physical e and i do not.
for a,n,b in product(range(6), repeat=3):
  role=[(e,i) for e,m in enumerate((a,n,b)) for i in range(m)]
  trace=[(j,('basis',i),('mark',i%2)) for j,(e,i) in enumerate(role) if e==1]
  canon=[(role[j],A,I) for j,A,I in trace]
  assert canon==[((1,i),('basis',i),('mark',i%2)) for i in range(n)]
  outside+=1
print(f'PASS: {N} complete same-root graph/factorial cases, {outside} outside ordinal canonicalization cases')
