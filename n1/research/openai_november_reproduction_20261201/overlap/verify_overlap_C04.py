#!/usr/bin/env python3
import itertools as it
from sympy import Matrix, eye, zeros, Rational, sqrt, expand
C=Matrix([[0,1],[-1,0]])
Cf=Matrix.diag(C,C)
Q=(Rational(3,5)*eye(2)).row_join(Rational(4,5)*C)
J=Q/sqrt(3)
F=Matrix([[2,1,0,-1],[0,3,5,2]])
def wedge(a,b,d):
 c={}
 for u,v in a.items():
  for w,x in b.items():
   if not u&w:
    par=sum((w&((1<<i)-1)).bit_count() for i in range(d) if (u>>i)&1)
    c[u|w]=c.get(u|w,0)+(-1)**par*v*x
 return c
def expform(A):
 d=A.rows
 lin={(1<<i)|(1<<j):A[i,j] for i,j in it.combinations(range(d),2) if A[i,j]!=0}
 acc=ans={0:1}
 for k in range(1,d//2+1):
  acc={u:expand(v/k) for u,v in wedge(acc,lin,d).items()}
  ans={u:expand(ans.get(u,0)+acc.get(u,0)) for u in set(ans)|set(acc)}
 return ans
def base(a,b,c,d,e,f):
 return Matrix([[0,a,b,c],[-a,0,d,e],[-b,-d,0,f],[-c,-e,-f,0]])
n=0; singular=0
for A0 in [base(1,2,3,5,7,11),base(1,0,0,0,0,0),base(0,0,0,0,0,1),base(3,4,5,0,0,0),base(0,0,0,3,-2,1),base(-2,1,1,2,-1,3)]:
 A=A0+3*J.T*C*J
 assert A.det()!=0
 B=(-3*C*J).col_join(F)
 K=Matrix.diag(3*C,zeros(2))
 whole=A.row_join(-B.T).col_join(B.row_join(K))
 w=expform(whole)
 actual={u>>4:expand(v/3) for u,v in w.items() if u&15==15}
 E=K+B*A.inv()*B.T
 expected={u:expand(expform(A)[15]*v/3) for u,v in expform(E).items()}
 for i in range(16):
  assert expand(expected.get(i,0)-actual.get(i,0))==0
  n+=1
 Cc=E[:2,:2]
 assert len(A0.nullspace())==len(Cc.nullspace())
 for f in A0.nullspace():
  assert expand((A.inv()*3*J.T*C*J*f-f).norm())==0
 for c in Cc.nullspace():
  z=A.inv()*3*J.T*C*c
  assert A0*z==zeros(4,1) and (J*z-c).applyfunc(expand)==zeros(2,1)
 n+=1; singular+=int(A0.det()==0)
 # Cross-kernel transpose sign and covariance.
 G=A.inv()*Cf
 assert (E[2:,:2]-sqrt(3)*F*G*Q.T).applyfunc(expand)==zeros(2)
 assert (E[2:,2:]-F*G*Cf.inv()*F.T).applyfunc(expand)==zeros(2)
 n+=2
print({"exact_assertions":n,"singular_backgrounds":singular})

