"""Exact rational jet test for native taskC, fixed occurrence order, repeated Twig labels.
No skew assumption on native pals (actual cab CAR may have symmetric contact).
All products graded by number of survivors, coefficients in Q[t]/t^3.
"""
from fractions import Fraction as F
from functools import lru_cache
from random import Random
rng=Random(311)
Z=(F(0),)*3; U=(F(1),F(0),F(0))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def smul(s,a): return tuple(s*x for x in a)
def mul(a,b): return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(3))
def jet(): return tuple(F(rng.randrange(-7,8),rng.randrange(1,8)) for _ in range(3))
def pf(A): 
 n=len(A)
 @lru_cache(None)
 def go(I):
  if not I:return U
  if len(I)%2:return Z
  v=Z
  for k in range(1,len(I)):
   J=I[1:k]+I[k+1:]
   v=add(v,smul((-1)**(k-1),mul(A[I[0]][I[k]],go(J))))
  return v
 return go(tuple(range(n)))
def mk(labels,pals,seats):
 n=len(labels)
 # sentinel index 0 and distinct occurrence indices 1..n, never native label axes.
 A=[[Z]*(n+1) for _ in range(n+1)]
 for i in range(n):
  A[0][i+1]=seats[labels[i]]; A[i+1][0]=smul(-1,A[0][i+1])
  for j in range(i+1,n):
   A[i+1][j+1]=pals[labels[i],labels[j]];A[j+1][i+1]=smul(-1,A[i+1][j+1])
 return A
def task(labels,pals,seats):
 # native ticketB, retaining degrees 0 and 1 only; creation multiplies nilpotent target θ.
 @lru_cache(None)
 def go(I):
  if not I: return U,Z
  s,t=go(I[1:]); out=[Z,mul(seats[I[0]],s)]
  for k in range(1,len(I)):
   s,t=go(I[1:k]+I[k+1:])
   z=smul((-1)**(k-1),pals[I[0],I[k]])
   out[0]=add(out[0],mul(z,s));out[1]=add(out[1],mul(z,t))
  return tuple(out)
 return go(tuple(labels))
for n in range(11):
 for _ in range(20):
  labels=[rng.randrange(4) for k in range(n)]
  pals={(i,j):jet() for i in range(4) for j in range(4)}
  seats={i:jet() for i in range(4)}
  A=mk(labels,pals,seats)
  p,q=task(labels,pals,seats)
  assert p==pf([r[1:] for r in A[1:]]) if n%2==0 else p==Z
  assert q==pf(A) if n%2 else q==Z
print("PASS 220 rational native taskC occurrence-list cases, degree-0/all-extinct and degree-1 retained seat, full second jets, nonskew pals and repeated labels")
# Full retained coefficient on ordered target subset R using m sentinel rows.
# The global (-1)^(m(m-1)/2) is needed because sentinels precede all occurrences.
def addD(A,B):
 C=A.copy()
 for S,v in B.items(): C[S]=add(C.get(S,Z),v)
 return C
def left(seat,A):
 B={}
 for i,s in enumerate(seat):
  for T,v in A.items():
   if i in T:continue
   S=tuple(sorted((i,)+T))
   B[S]=add(B.get(S,Z),smul((-1)**sum(j<i for j in T),mul(s,v)))
 return B
def task_full(labels,pals,seats):
 @lru_cache(None)
 def go(I):
  if not I:return {():U}
  out=left(seats[I[0]],go(I[1:]))
  for k in range(1,len(I)):
   q=smul((-1)**(k-1),pals[I[0],I[k]])
   out=addD(out,{T:mul(q,v) for T,v in go(I[1:k]+I[k+1:]).items()})
  return out
 return go(tuple(labels))
from itertools import combinations
for n in range(9):
 for _ in range(10):
  labels=[rng.randrange(4) for k in range(n)]
  pals={(i,j):jet() for i in range(4) for j in range(4)}
  seats={i:[jet() for j in range(4)] for i in range(4)}
  B=task_full(labels,pals,seats)
  for m in range(5):
   for R in combinations(range(4),m):
    A=[[Z]*(m+n) for _ in range(m+n)]
    for i in range(n):
     for l,r in enumerate(R):
      A[l][m+i]=seats[labels[i]][r];A[m+i][l]=smul(-1,A[l][m+i])
     for j in range(i+1,n):
      A[m+i][m+j]=pals[labels[i],labels[j]];A[m+j][m+i]=smul(-1,A[m+i][m+j])
    assert B.get(R,Z)==smul((-1)**(m*(m-1)//2),pf(A))
print("PASS 1440 retained-subset coefficients through second jets, full exterior native taskC and m=0..4 sentinels")
# Native Scion.beamT multiplies issue by exp(boat Delta); actual ordered pair
# entries C_{ab} are the two-slot crumb of boat (not unsorted native matrix).
# Test full convolution with the quadratic exponential, arbitrary sparse shape.
def wedgeD(A,B):
 C={}
 for I,u in A.items():
  for J,v in B.items():
   if set(I)&set(J):continue
   sign=(-1)**sum(i>j for i in I for j in J)
   R=tuple(sorted(I+J))
   C[R]=add(C.get(R,Z),smul(sign,mul(u,v)))
 return C
for n in range(9):
 for _ in range(8):
  labels=[rng.randrange(4) for k in range(n)]
  pals={(i,j):jet() for i in range(4) for j in range(4)}
  seats={i:[jet() for j in range(4)] for i in range(4)}
  C=[[Z]*4 for i in range(4)]
  for i,j in combinations(range(4),2):
   C[i][j]=jet();C[j][i]=smul(-1,C[i][j])
  # exp quadratic = 1+K+K²/2 for 4 target slots
  K={(i,j):C[i][j] for i,j in combinations(range(4),2)}
  expK=addD(addD({():U},K),{I:smul(F(1,2),v) for I,v in wedgeD(K,K).items()})
  B=wedgeD(task_full(labels,pals,seats),expK)
  for m in range(5):
   for R in combinations(range(4),m):
    A=[[Z]*(m+n) for _ in range(m+n)]
    for a,b in combinations(range(m),2):
     A[a][b]=smul(-1,C[R[a]][R[b]]);A[b][a]=smul(-1,A[a][b])
    for i in range(n):
     for l,r in enumerate(R):
      A[l][m+i]=seats[labels[i]][r];A[m+i][l]=smul(-1,A[l][m+i])
     for j in range(i+1,n):
      A[m+i][m+j]=pals[labels[i],labels[j]];A[m+j][m+i]=smul(-1,A[m+i][m+j])
    assert B.get(R,Z)==smul((-1)**(m*(m-1)//2),pf(A))
print("PASS 1152 full beamT issue×exp(boat) retained subset coefficient jets: sentinel block is NEGATIVE ordered output pair matrix")
