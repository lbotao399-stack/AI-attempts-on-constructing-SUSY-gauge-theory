import sympy as s
from itertools import combinations,permutations
I=s.I
g=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
E=s.eye(4);G5=s.diag(1,1,-1,-1);P=(E+G5)/2
# Exact all-axis inversion seam integers coordinate by coordinate.
n=0
for N in range(2,13):
 for cut in range(N):
  def k(z):return ((z-cut-1)%N)+cut+1
  for root in range(N):
   def r(z):return (2*root-z)%N
   def m(z):
    a=2*k(root)-k(z)-k(r(z))
    assert a%N==0
    return a//N
   assert m(root)==0
   for z in range(N):
    assert r((z+1)%N)==(r(z)-1)%N
    assert (m(z)+m((z+1)%N))%2==((z==cut)+((r(z)-1)%N==cut))%2
    assert m(r(z))==m(z)
    n+=1
# Pure even coordinate permutations about differing root coordinates:
# per moved axis, use root old coord a and target root b.
mcount=0
for N in range(2,10):
 cut=N//2
 def k(z):return ((z-cut-1)%N)+cut+1
 for a in range(N):
  for b in range(N):
   def r(z):return (b+z-a)%N
   def m(z):return (k(b)+k(z)-k(a)-k(r(z)))//N
   for z in range(N):
    assert (k(b)+k(z)-k(a)-k(r(z)))%N==0
    assert (m(z)+m((z+1)%N))%2==((z==cut)+(r(z)==cut))%2
    mcount+=1
assert G5.T*C*G5==C and G5.det()==1
for nu in range(4):
 assert G5*g[nu]*G5==-g[nu]
 assert G5.T*C*g[nu]*G5*G5==-C*g[nu]*G5
for (i,j),(k,l) in [(a,b) for a in combinations(range(4),2) for b in combinations(range(4),2)]:
 S=(g[i]-g[j])*(g[k]-g[l])/2
 assert s.simplify(S.H*S-E)==s.zeros(4)
 assert s.simplify(S.T*C*S-C)==s.zeros(4) and s.simplify(S.det()-1)==0 and s.simplify(S*G5-G5*S)==s.zeros(4)
 def swap(v,a,b):return b if v==a else a if v==b else v
 for u in range(4):
  assert s.simplify(S*g[u]*S.H-g[swap(swap(u,k,l),i,j)])==s.zeros(4)
# Symmetric/antisymmetric same-chirality current constant split.
Gsum=sum(g,s.zeros(4))
for mu in range(4):
 K=(g[mu]*Gsum-E)*C
 assert s.simplify(K.T-K)==s.zeros(4)
 assert s.simplify((K*P).T-K*P)==s.zeros(4)
 assert (C*P).T==-C*P
 assert s.simplify((g[mu]*Gsum+2*E)*C+Gsum*g[mu]*C-4*C)==s.zeros(4)
# Ordinary exact exterior pair-average sign, using independent four
# auxiliary and four raw letters and a rational test antisymmetric B.
def mul(A,B):
 R={}
 for a,v in A.items():
  for b,w in B.items():
   if a&b:continue
   sign=(-1)**sum((b&((1<<i)-1)).bit_count() for i in range(8) if a>>i&1)
   R[a|b]=R.get(a|b,0)+sign*v*w
 return {k:s.simplify(v) for k,v in R.items() if s.simplify(v)!=0}
def add(A,B):
 R=A.copy()
 for i,v in B.items():R[i]=R.get(i,0)+v
 return {k:s.simplify(v) for k,v in R.items() if s.simplify(v)!=0}
def form(M,o):
 return {(1<<(o+i))|(1<<(o+j)):M[i,j] for i,j in combinations(range(4),2) if M[i,j]!=0}
def exp(A):
 ans={0:s.Integer(1)};p=ans.copy()
 for j in range(1,5):
  p=mul(p,A);ans=add(ans,{k:v/s.factorial(j) for k,v in p.items()})
 return ans
B=s.Matrix([[0,2,1,0],[-2,0,3,1],[-1,-3,0,4],[0,-1,-4,0]])
gauss=exp(add(form(-C,0),form(B,4)));K=exp(form(-C,0)).get(15,0)
Z=exp(form(B,4)).get(240,0)
for p in range(4):
 for q in range(4):
  sigp={(1<<p):1,(1<<(p+4)):1}
  sigq={(1<<q):1,(1<<(q+4)):1}
  rawp={(1<<(p+4)):1};rawq={(1<<(q+4)):1}
  lhs=mul(gauss,mul(sigp,sigq)).get(255,0)
  rhs=K*(mul(exp(form(B,4)),mul(rawp,rawq)).get(240,0)+C[q,p]*Z)
  assert lhs==rhs
print("PASS",n,"AP inversion seam cases,",mcount,"translated permutation-axis cases; 36 spin lift products, axial inversion sign, symmetric QQ coefficient, 16 exact auxiliary ordered-pair signs")
