import sympy as S
from itertools import combinations, product
q=S.Rational
Iu=S.I
J=S.Matrix([[0,1],[-1,0]])
J8=S.diag(J,J,J,J);G8=S.diag(1,1,1,1,-1,-1,-1,-1);I=S.eye(8);P=(I+G8)/2
def pf(A):
 if A.rows==0:return S.Integer(1)
 return sum((-1)**(j+1)*A[0,j]*pf(A.extract([i for i in range(1,A.rows) if i!=j],[i for i in range(1,A.rows) if i!=j])) for j in range(1,A.rows) if A[0,j])
def rot(i,j,c,s):
 A=S.eye(4);A[i,i]=A[j,j]=c;A[i,j]=s;A[j,i]=-s
 return A
U=S.kronecker_product(rot(0,2,q(3,5),q(4,5))*rot(1,3,q(5,13),q(12,13))*rot(0,1,q(8,17),q(15,17)),S.eye(2))
# Actual centered Phi coefficient <12,34| X_word |Psi>; X plus=J creator, minus=remover.
def phi(W):
 ket={}
 for O in combinations(range(8),W.cols):
  v=W.extract(O,range(W.cols)).det() if W.cols else S.Integer(1)
  if v:ket[O]=v
 result={}
 for O,v in ket.items():
  # Unique possible X word to reach plus vacuum: paired partner for plus holes, identity for minus occupied.
  word=sorted([a^1 for a in set(range(4))-set(O)]+[a for a in O if a>=4])
  h=list(O); coeff=v
  for a in reversed(word):
   creator=a<4; b=a^1 if creator else a; normsign=(-1)**(a%2) if creator else 1
   coeff*=normsign*(-1)**sum(i<b for i in h)
   if creator:h.append(b);h.sort()
   else:h.remove(b)
  assert h==list(range(4))
  result[tuple(word)]=result.get(tuple(word),0)+coeff
 assert sum(S.conjugate(x)*x for x in result.values())==1
 return result
def qr(rows):
 out=[]
 for w in rows:
  w=S.Matrix([w]);out.extend([list(w),list(w.conjugate()*J8)])
 return S.Matrix(out)
rows=[[1,Iu,2,0,0,0,0,0],[q(1,3),0,Iu,3,0,0,0,0],[0,0,0,0,q(1,2),Iu,1,0]]
Rs=[qr(rows),qr([[S.sympify(x)/100 for x in row] for row in rows]),qr([rows[0],rows[0],rows[2]]),qr([[0]*8]*3)]
Gout=S.diag(1,1,1,1,-1,-1);Jout=S.diag(J,J,J)
n=0; ctest=0
for pair in ([0,1],[0,2],[0,1,2],[]):
 W=U[:,[2*i+k for i in pair for k in (0,1)]];Pi=W*W.T; D=P*Pi+(I-P)*(I-Pi)
 coeffs=phi(W)
 for R in Rs:
  assert R*J8==Jout*R.conjugate() and R*G8==Gout*R
  M=R.conjugate().T*R
  assert M*G8==G8*M and M*J8==J8*M.conjugate()
  # Symplectic paired source columns transform by R (real J source convention); exterior coefficient matrix minors.
  n2=0
  for k in set(map(len,coeffs)):
   for out in combinations(range(6),k):
    x=S.expand(sum(v*R.extract(out,inp).det() for inp,v in coeffs.items() if len(inp)==k))
    n2+=S.expand(S.conjugate(x)*x)
  n2=S.simplify(n2)
  det=(M+(I-M)*D).det(method='domain-ge')
  assert S.simplify(n2-det)==0,(pair,n2,det)
  n+=1
 # positive paired variable coefficient check by Boolean finite differences
 vals={}
 C=-J8*G8
 for mask in range(16):
  M=S.diag(*[int(mask>>i&1) for i in range(4) for _ in (0,1)])
  DM=M+(I-M)*D*(I-M)
  vals[mask]=pf(C*DM)/pf(C)
 for mask in range(16):
  c=sum((-1)**((mask^sub).bit_count())*vals[sub] for sub in range(16) if sub&~mask==0)
  assert c>=0
  ctest+=1
 assert vals[15]==1
print('PASS',n,'complex rectangular weighted row identities,',ctest,'positive multiaffine coefficient checks')
