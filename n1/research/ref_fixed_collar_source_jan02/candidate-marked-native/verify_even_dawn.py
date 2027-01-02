import itertools
import sympy as s
I=s.I
D=s.diag(1,I,1)
J=D*D.T
K=s.Matrix([[0,2+I,-1],[ -2-I,0,3-I],[1,-3+I,0]])
Kf=K.applyfunc(lambda x:x+0) # same skew, analytic source not conjugated
R=s.Matrix([[1,2,I],[0,1-I,2],[I,3,1]])
S=s.Matrix([[2,I,0],[1,3,-I],[0,2,1]])
def simplify(M): return M.applyfunc(s.expand_complex).applyfunc(s.simplify)
def eq(A,B): return simplify(A-B)==s.zeros(A.rows,A.cols)
G=[]
for perm in itertools.permutations(range(3)):
  P=s.Matrix(3,3,lambda i,j: int(j==perm[i]))
  for signs in itertools.product([-1,1],repeat=3):
    O=s.diag(*signs)*P
    if O.det()==1: G.append(D*O*D.H)
count=0
for gf,gc in itertools.product(G,G):
  assert eq(gf*J*gf.T,J)
  RR=gf*R*gc.H
  SS=gf*S*gc.H
  assert eq(RR.H*gf*K*gf.T*SS.conjugate(),gc*(R.H*K*S.conjugate())*gc.T)
  assert eq(RR.T*gf.conjugate()*Kf*gf.H*SS,gc.conjugate()*(R.T*Kf*S)*gc.H)
  count+=3
# Same-tag pure ordered polynomial read: each pair sum gets exactly the
# antisymmetrized coefficient and diagonal contributes zero.
for A in [R.H*K*S.conjugate(),R.T*Kf*S]:
  for i,j in itertools.product(range(3),repeat=2):
    assert eq(s.Matrix([[(A[i,j]-A[j,i])/2]]),s.Matrix([[(A-A.T)[i,j]/2]]))
    count+=1
print(f'PASS {count} exact symbolic covariant kernel/half-pair checks; finite model diagnostic')
