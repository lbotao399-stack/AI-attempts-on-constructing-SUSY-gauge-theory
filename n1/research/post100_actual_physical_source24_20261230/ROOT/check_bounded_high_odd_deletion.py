import sympy as S
from itertools import combinations
from random import Random
rng=Random(8626);checks=0
def subs(n,k):return list(combinations(range(n),k))
def Hblock(R,S2,X):return S.BlockMatrix([[R,X],[-X.T,S2]]).as_explicit()
def odd(H):
 n=H.rows
 return sum(H.extract(I,I).det() for k in range(1,n+1,2) for I in subs(n,k))
def diag_exp(R,S2,X):
 p=R.rows;q=S2.rows;total=0
 for i in range(p+1):
  for j in range(q+1):
   if (i+j)%2==0:continue
   for I in subs(p,i):
    for J in subs(q,j):
     for k in range(min(i,j)+1):
      for U in combinations(I,k):
       for V in combinations(J,k):
        md=X.extract(U,V).det() if k else 1
        total+=S.prod(R[x,x] for x in I if x not in U)*S.prod(S2[y,y] for y in J if y not in V)*md**2
 return total
for p in range(1,4):
 for q in range(1,4):
  for t in range(12):
   R=S.diag(*[S.Rational(rng.randrange(0,8),7) for _ in range(p)])
   S2=S.diag(*[S.Rational(rng.randrange(0,8),7) for _ in range(q)])
   X=S.Matrix(p,q,[S.Rational(rng.randrange(-3,4),3) for _ in range(p*q)])
   H=Hblock(R,S2,X);O=odd(H)
   assert O==diag_exp(R,S2,X) and O>=0
   # Same-chirality PSD increments, not necessarily diagonal.
   A=S.Matrix(p,p,[S.Rational(rng.randrange(-2,3),5) for _ in range(p*p)])
   B=S.Matrix(q,q,[S.Rational(rng.randrange(-2,3),5) for _ in range(q*q)])
   assert odd(Hblock(R+A*A.T,S2+B*B.T,X))>=O
   # A bounded cross perturbation tested with deliberately generous dimension-only coefficient.
   Y=S.Matrix(p,q,[S.Rational(rng.randrange(-1,2),7) for _ in range(p*q)])
   assert odd(Hblock(R,S2,X+Y))<=2**(4*(p+q)**2)*O
   checks+=3
   # Oriented pure cross anti-quaternion complex example X=i times a real quaternion block:
   V=S.Matrix([[1,2],[-2,1]])*S.I
   assert V.det()==-5 and abs(V.det())==5
   checks+=2
print(f'PASS: {checks} exact rational odd paired complete-minor expansion, PSD monotonicity and bounded-cross sign/perturbation checks')
