import sympy as S
from itertools import combinations
q=S.Rational
J=S.Matrix([[0,1],[-1,0]])
G=S.diag(1,1,1,1,-1,-1,-1,-1)
C=S.diag(-J,-J,J,J)
I=S.eye(8)
P=(I+G)/2
def pf(M):
 n=M.rows
 if n==0:return S.Integer(1)
 return sum((-1)**(j+1)*M[0,j]*pf(M.extract([i for i in range(1,n) if i!=j],[i for i in range(1,n) if i!=j])) for j in range(1,n) if M[0,j])
def rot(i,j,c,s):
 A=S.eye(4);A[i,i]=A[j,j]=c;A[i,j]=s;A[j,i]=-s
 return A
T=S.kronecker_product(rot(0,2,q(3,5),q(4,5))*rot(1,3,q(5,13),q(12,13))*rot(0,1,q(8,17),q(15,17)),S.eye(2))
n=0
for basis in (S.eye(8),T):
 for pairs in ([0,1],[0,2],[0,1,2],[],[0,1,2,3]):
  cols=[2*i+k for i in pairs for k in (0,1)]
  W=basis[:,cols];Pi=W*W.T
  D=P*Pi+(I-P)*(I-Pi)
  minors=[]
  for O in combinations(range(8),len(cols)):
   weight=W.extract(O,range(len(cols))).det()**2 if cols else S.Integer(1)
   if weight: minors.append((set(O),weight))
  for ss in ([q(3,5),q(5,13),q(8,17),q(7,25)],[1,0,q(3,5),1],[0,0,0,0],[1,1,1,1]):
   sr=[S.Integer(s) for s in ss for _ in (0,1)]
   ms=[1-s*s for s in sr]
   M=S.diag(*ms); A=S.diag(*sr)
   DM=M+A*D*A
   X=C*DM
   assert X.T==-X
   p=pf(X)/pf(C)
   assert p>=0
   norm2=0
   for O,weight in minors:
    # degree weighting by plus-holes, minus-particles
    slots=(set(range(4))-O)|(set(range(4,8))&O)
    norm2+=weight*S.prod(ms[i] for i in slots)
   assert norm2==p**2
   assert DM.det()==norm2
   n+=1
print('PASS',n,'actual quaternionic noncommuting M and rank/index/singular cases')
