from itertools import product
from functools import lru_cache
import random
# Exact integer exterior algebra, tuple word canonicalized by bit signs.
def add(A,B,c=1):
 R=A.copy()
 for k,v in B.items():
  R[k]=R.get(k,0)+c*v
 return {k:v for k,v in R.items() if v}
def smul(A,c):return {k:c*v for k,v in A.items() if c*v}
def mul(A,B):
 R={}
 for a,v in A.items():
  for b,w in B.items():
   if a&b:continue
   sign=(-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if (a>>i)&1)
   R[a|b]=R.get(a|b,0)+sign*v*w
 return {k:v for k,v in R.items() if v}
def gen(i):return {1<<i:1}
def word(w):
 R={0:1}
 for i in w:R=mul(R,gen(i))
 return R
def deriv(A,i,right=True):
 R={}
 for a,v in A.items():
  if a>>i&1:
   cnt=(a>>(i+1)).bit_count() if right else (a&((1<<i)-1)).bit_count()
   R[a^(1<<i)]=(-1)**cnt*v
 return R
def makeW(k):
 @lru_cache(None)
 def Wword(w):
  if not w:return {0:1}
  R=mul(gen(w[0]),Wword(w[1:]))
  for j in range(1,len(w)):
   x=k(w[0],w[j])
   if x:R=add(R,Wword(w[1:j]+w[j+1:]),(-1)**(j-1)*x)
  return R
 def W(A):
  R={}
  for a,v in A.items():
   w=tuple(i for i in range(a.bit_length()) if a>>i&1)
   R=add(R,Wword(w),v)
  return R
 return W,Wword
def kap(i,j):
 # actual C(q,p) spin blocks [0,1,2,3], color/site blocks of 4.
 if i//4!=j//4:return 0
 i%=4;j%=4
 return {(0,1):-1,(1,0):1,(2,3):1,(3,2):-1}.get((i,j),0)
W,Ww=makeW(kap);Wi,Wiw=makeW(lambda i,j:-kap(i,j))
V,Vw=makeW(lambda i,j: (2 if (i,j)==(0,2) else -2 if (i,j)==(2,0) else 0))
WV,WVw=makeW(lambda i,j:kap(i,j)+(2 if (i,j)==(0,2) else -2 if (i,j)==(2,0) else 0))
n=0
for l in range(6):
 for w in product(range(4),repeat=l):
  A=word(w)
  assert W(A)==Ww(w)
  assert Wi(W(A))==A
  assert W(V(A))==WV(A)
  for i in range(4):
   assert Wi(deriv(W(A),i))==deriv(A,i)
   M=mul(A,gen(i))
   for j in range(4):M=add(M,deriv(A,j),-kap(j,i))
   assert Wi(mul(W(A),gen(i)))==M
  n+=1
def cross(blocks):
 w=tuple((b,i) for b,L in enumerate(blocks) for i in L)
 @lru_cache(None)
 def go(w):
  if not w:return {0:1}
  b,i=w[0]
  R=mul(gen(i),go(w[1:]))
  for j in range(1,len(w)):
   c,k=w[j]
   if b!=c and kap(i,k):
    R=add(R,go(w[1:j]+w[j+1:]),-(-1)**(j-1)*kap(i,k))
  return R
 return go(w)
random.seed(123)
for z in range(784):
 blocks=[tuple(random.randrange(8) for _ in range(random.randrange(4))) for _ in range(3)]
 A={0:1}
 for block in blocks:A=mul(A,Ww(block))
 assert Wi(A)==cross(blocks)
# 3 colors, one site, actual upper/lower C and centered bilinears.
def B(ch):
 R={}
 for a in range(3):
  i=4*a+(0 if ch==0 else 2);j=i+1
  R=add(R,word((i,j)),2 if ch==0 else -2)
 return R
Bp,Bm=B(0),B(1)
for ch,Bs in enumerate([Bp,Bm]):
 Bphys=W(Bs)
 assert Bphys==add(Bs,{0:1},-6)
 assert Wi(mul(Bphys,Bphys))==add(add(mul(Bs,Bs),Bs,-4),{0:1},-12)
 for u in range(12):
  P_u=gen(u) if ((u%4)//2)==ch else {}
  assert Wi(mul(Bphys,gen(u)))==add(mul(Bs,gen(u)),P_u,-2)
assert Wi(mul(W(Bp),W(Bm)))==mul(Bp,Bm)
for i in range(12):
 for j in range(12):
  assert Wi(mul(gen(i),gen(j)))==add(mul(gen(i),gen(j)),{0:1},-kap(i,j))
print("PASS",n,"all ordered words incl repeats, inverse/composition/right derivative/multiplication; 784 mixed cross-block tests; exact 3-color centered B collision and all 144 ordered strength pair contacts")
# Actual charge conjugation C=-kappa. Every skew M defines D'=-CM
# with D'^T C = C D'. Exact form (1/2 sum over ordered p,q).
random.seed(429)
nresponse=0
for nslots in (4,8,12):
 for k in range(24):
  C=[[-kap(i,j) for j in range(nslots)] for i in range(nslots)]
  M=[[0]*nslots for _ in range(nslots)]
  Q={}
  for i in range(nslots):
   for j in range(i+1,nslots):
    M[i][j]=random.randrange(-4,5);M[j][i]=-M[i][j]
    Q=add(Q,word((i,j)),M[i][j])
  D=[[-sum(C[i][k]*M[k][j] for k in range(nslots)) for j in range(nslots)] for i in range(nslots)]
  tr=sum(D[i][i] for i in range(nslots))
  assert tr%2==0
  assert sum(M[i][j]*kap(i,j) for i in range(nslots) for j in range(nslots))==-tr
  for r in range(nslots):
   expected=add(mul(Q,gen(r)),gen(r),tr//2)
   for p in range(nslots):expected=add(expected,gen(p),-D[r][p])
   assert Wi(mul(Q,gen(r)))==expected
   nresponse+=1
print("PASS",nresponse,"literal skew C D-prime quadratic/turn contact identities including trace and row signs")
