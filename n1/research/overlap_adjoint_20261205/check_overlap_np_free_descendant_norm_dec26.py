"""Exact separated free OS norm of O=delta f++² and D=partial_+^dot J_+dot+.
Native Clifford convention, Ward normalization a=1, no physical coefficient claim.
"""
import sympy as s
from itertools import combinations,product
I=s.I; P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
E=s.eye(2); Z=s.zeros(2)
def block(A,B,C,D):return A.row_join(B).col_join(C.row_join(D))
G=[block(Z,-I*p,I*p,Z) for p in P]+[block(Z,E,E,Z)]
J=s.Matrix([[0,1],[-1,0]])
C=block(-J,Z,Z,J);Ci=C.inv();R=C*G[3]
t=[(g*Ci)[:2,2:] for g in G]
ed=Ci[2:,2:].inv() # upper dotted epsilon: inverse of native lower C^-1 block
planes=list(combinations(range(4),2))
A=[(G[i]*G[j]*Ci)[0,0] for i,j in planes]
V=[[sum(ed[a,b]*t[mu][0,b] for b in range(2)) for mu in range(4)] for a in range(2)]
# native J_{+ d +}=2 sqrt(a/16) f X_d = 1/2 f X_d at a=1
for p,(i,j) in enumerate(planes):
 for d in range(2):
  B=sum((t[mu][0,d]*G[i]*G[j]*G[mu] for mu in range(4)),s.zeros(4))
  assert all(s.simplify(B[0,k]-(2*A[p] if k==2+d else 0))==0 for k in range(4))
x=s.symbols('x1:5',real=True);r2=sum(z*z for z in x);f0=1/r2
point=dict(zip(x,[0,0,0,-1]))
second={(i,j):-s.diff(f0,x[i],x[j]) for i,j in product(range(4),repeat=2)}
def FF(p,q):
 i,j=p;k,l=q
 return (-1 if 3 in p else 1)*(int(j==l)*second[i,k]-int(j==k)*second[i,l]-int(i==l)*second[j,k]+int(i==k)*second[j,l])
spin=R*(-sum((G[i]*x[i] for i in range(4)),s.zeros(4))*Ci/r2**2)
assert spin.subs(point)==s.eye(4)
FG={(p,q):FF(p,q) for p,q in product(planes,repeat=2)}
assert all(s.simplify(FG[p,q].subs(point)-4*int(p==q))==0 for p,q in FG)
A2=sum(s.conjugate(a)*a for a in A)
normO=2*3*(4*A2)**2
normDF=0;normDfull=0
# derivative factor -eps_mu, where eps_mu is coordinate reflection sign (spatial+, time-)
eref=[1,1,1,-1]
for p,q in product(range(6),repeat=2):
 for a,b in product(range(2),repeat=2):
  for mu,nu in product(range(4),repeat=2):
   coeff=s.conjugate(A[p]*V[a][mu])*A[q]*V[b][nu]
   if coeff==0:continue
   fg=FG[planes[p],planes[q]]
   ss=spin[2+a,2+b]
   c=-eref[mu]*coeff
   normDF+=c*s.diff(fg,x[mu],x[nu]).subs(point)*ss.subs(point)
   normDfull+=c*s.diff(fg*ss,x[mu],x[nu]).subs(point)
normDF=s.simplify(3*normDF/4)
normDfull=s.simplify(3*normDfull/4)
print('f coefficients',A,'sum square',A2)
print('O coefficient',normO,'D differentiated F only',normDF,'D full product derivative',normDfull)
assert normDF==normDfull and normDF>0 and normO>0
print('r*normD/normO (point-kernel normalization):',s.simplify(normDfull/normO))
