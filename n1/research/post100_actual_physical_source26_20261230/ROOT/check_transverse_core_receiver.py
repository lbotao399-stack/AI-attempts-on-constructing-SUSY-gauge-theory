import sympy as S
from random import Random
rng=Random(764)
checks=0
for n in range(4,8):
 for k in range(1,min(n-1,4)):
  for t in range(6):
   # Native smaller subspace V includes first k+1 coordinates; graph strong G first k.
   g=k; v=k+1; tail=n-v
   if tail<1:continue
   J=S.Matrix(tail,g,[S.Rational(rng.randrange(-3,4),5) for _ in range(tail*g)])
   E_G=S.eye(n)[:,:g]; E_M=S.eye(n)[:,v:]; E_D=S.eye(n)[:,g:v]
   R=E_G+E_M*J
   P=R*(R.T*R).inv()*R.T; C=S.eye(n)-P
   X=S.Matrix(n,n,[rng.randrange(-2,3) for _ in range(n*n)]); T=X-X.T
   m=S.Rational(1,5); K=(m*S.eye(n)+T).inv()
   L=K-K*R*(R.T*K*R).inv()*R.T*K
   assert L*R==S.zeros(n,g)
   assert R.T*L==S.zeros(g,n)
   assert L*E_G==-L*E_M*J
   assert E_G.T*L==-J.T*E_M.T*L
   VG=E_G*E_G.T; VD=E_D*E_D.T; VV=VG+VD
   assert VV*L*VV==VG*L*VV+VD*L*VG+VD*L*VD
   assert (VG*L*VV).rank()<=g and (VD*L*VG).rank()<=g
   checks+=7
print(f'PASS: {checks} exact rational graph right-inverse, transverse kinetic receiver and rank decomposition checks')
