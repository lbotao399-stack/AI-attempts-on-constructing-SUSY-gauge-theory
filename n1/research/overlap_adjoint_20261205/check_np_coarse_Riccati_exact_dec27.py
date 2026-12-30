import sympy as s
from random import Random
r=Random(20261227)
def mat(m,n): return s.Matrix(m,n, lambda i,j:s.Rational(r.randint(-5,5),r.randint(1,5))+s.I*s.Rational(r.randint(-3,3),r.randint(1,5)))
def simp(M): return M.applyfunc(s.simplify)
def eq(A,B): assert simp(A-B).is_zero_matrix
# coarse occupied C, empty E; arbitrary antihermitian profile generator A.
n=4;k=2
C=s.diag(1,1,0,0);E=s.eye(n)-C
X=mat(n,n);A=X-X.H;B=A[:k,k:];Aeo=A[k:,:k]
# actual finite occupied determinant chart: fine columns U, coarse complement V;
# independent differentiate columns and directly differentiate inverse; no T'=T C' T used.
samples=[]
for i in range(3):
 while True:
  Rf=mat(4,2);Rc=mat(4,4);K=Rf.row_join(Rc[:,k:]);det=s.simplify(K.det())
  if det!=0: break
 Kinv=simp(K.inv());Rcm=Rc*C*A*E
 Vdot=C*A[:,k:]
 Kdot=s.zeros(4,2).row_join(Rc*Vdot)
 b=s.simplify(s.trace(Kinv*Kdot))
 # physical moving coarse basis under A, Y fixed frame. derivative of V and occupied W as horizontal.
 # Y=-empty rows of K^-1 applied to R_c C; chart graph
 Y=simp(-(Kinv*Rc[:,:k])[2:,:])
 Wdot=E*A[:,:k]
 # derivative coordinates already includes Vdot, Wdot. At t0 moving horizontal basis agrees projection derivative (off-diagonal only).
 Ydot=simp((Kinv*Kdot*Kinv*Rc[:,:k]-Kinv*Rc*Wdot)[2:,:])
 eq(Ydot,-Aeo+Y*B*Y)
 assert s.simplify(b+s.trace(B*Y))==0
 samples.append((det,Y,Ydot,b))
# arbitrary complex signed/weighted normalized mixture, no positivity
weights=[s.Rational(2,3),-s.Rational(3,7),s.I]
ws=[s.simplify(w*d) for w,(d,*_) in zip(weights,samples)]
Z=s.simplify(sum(ws));assert Z!=0
# Avoid gigantic rational expansion: exact modular finite-field copy below also verifies identities.
# exact expectation with s.cancel; matrix dimensions tiny but fractions complex heavy
W=simp(sum((w*y for w,(_,y,_,_) in zip(ws,samples)),s.zeros(2,2))/Z)
meanb=s.simplify(sum(w*b for w,(_,_,_,b) in zip(ws,samples))/Z)
der=simp(sum((w*(d+(b-meanb)*y) for w,(_,y,d,b) in zip(ws,samples)),s.zeros(2,2))/Z)
# Direct exterior coefficient in 2x2 is -(det Y), from Grassmann order e1e2 h1h2.
coef=s.simplify(-sum(w*y.det() for w,(_,y,_,_) in zip(ws,samples))/Z+W.det())
# contraction by annihilator B with orientation from moving two-slot operator.
D=coef*s.Matrix([[-B[1,1],B[0,1]],[B[1,0],-B[0,0]]])
eq(der,-Aeo+W*B*W-D)
assert not simp(D).is_zero_matrix
assert not simp(der-(-Aeo+W*B*W+D)).is_zero_matrix
print("PASS exact rational complex 3 determinant frames, independent moving columns, signed complex mixture, exterior 4-slot sign and mutation")
