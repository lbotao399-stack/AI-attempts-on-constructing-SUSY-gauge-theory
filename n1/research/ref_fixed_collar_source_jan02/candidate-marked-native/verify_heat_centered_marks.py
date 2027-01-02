import itertools
import sympy as s
n=4
K=s.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]]) # actual -C spin
B=s.Matrix([[2,1,0,0],[1,2,0,0],[0,1,2,1],[0,0,1,2]])/3
D=K-B*K*B.T
def add(F,G):
 H=F.copy()
 for k,v in G.items():H[k]=H.get(k,0)+v
 return {k:s.expand(v) for k,v in H.items() if s.expand(v)!=0}
def scale(F,x):return {k:x*v for k,v in F.items() if x*v!=0}
def mul(F,G):
 H={}
 for x,u in F.items():
  for y,v in G.items():
   if x&y:continue
   sign=(-1)**sum((y&((1<<i)-1)).bit_count() for i in range(n) if x>>i&1)
   H=add(H,{x|y:sign*u*v})
 return H
def wick_word(word,C):
 if not word:return {0:1}
 i,*rest=word
 H=mul({1<<i:1},wick_word(rest,C))
 for j,v in enumerate(rest):
  H=add(H,scale(wick_word(rest[:j]+rest[j+1:],C),(-1)**j*C[i,v]))
 return H
def wick(F,C):
 H={}
 for m,k in F.items():H=add(H,scale(wick_word([i for i in range(n) if m>>i&1],C),k))
 return H
def subst(F,B):
 H={}
 for m,k in F.items():
  P={0:k}
  for i in range(n):
   if m>>i&1:P=mul(P,{1<<j:B[i,j] for j in range(n) if B[i,j]!=0})
  H=add(H,P)
 return H
def deriv(F,A):
 H={}
 for m,k in F.items():
  W=[i for i in range(n) if m>>i&1]
  for i,w in enumerate(W):
   P={0:k}
   for j,r in enumerate(W):
    P=mul(P,{1<<r:1} if j!=i else {1<<u:A[w,u] for u in range(n) if A[w,u]!=0})
   H=add(H,P)
 return H
def contract(F,C):
 H={}
 for m,k in F.items():
  W=[i for i in range(n) if m>>i&1]
  for i,j in itertools.combinations(range(len(W)),2):
   rest=m^(1<<W[i])^(1<<W[j])
   H=add(H,{rest:k*((-1)**(i+j-1))*C[W[i],W[j]]})
 return H
Bp=s.Matrix([[1,0,0,2],[0,1,1,0],[0,0,2,1],[1,0,0,1]])/7
A=Bp*B.inv()
Dp=-Bp*K*B.T-B*K*Bp.T
u=s.symbols('u')
for m in range(16):
 P={m:1}
 assert wick(subst(P,B),K)==subst(wick(P,B*K*B.T),B)
 assert subst(wick(P,K),B)==wick(subst(wick(P,D),B),K)
 expected=subst(add(deriv(wick(P,D),A),wick(contract(P,Dp),D)),B)
 Bsym=B+u*Bp; Dsym=K-Bsym*K*Bsym.T
 lhs=subst(wick(P,Dsym),Bsym)
 got={i:s.diff(v,u).subs(u,0) for i,v in lhs.items()}
 got={i:v for i,v in got.items() if v!=0}
 assert got==expected
print('all 16 exact exterior masks: covariance conjugation and both gauge derivative contacts PASS')
