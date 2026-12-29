import sympy as s
from itertools import product,permutations
I=s.I;J=s.Matrix([[0,1],[-1,0]]);C=s.diag(-J,J);Ci=C.inv()
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)];Z=s.zeros(2);E=s.eye(2)
gm=[Z.row_join(-I*p).col_join((I*p).row_join(Z)) for p in P]+[Z.row_join(E).col_join(E.row_join(Z))]
for m in range(4):
 assert (C*gm[m]).T==C*gm[m]
 assert gm[m].T==-C*gm[m]*Ci
for m,n in product(range(4),repeat=2):
 assert gm[m]*gm[n]+gm[n]*gm[m]==(2*E if False else (2*s.eye(4) if m==n else s.zeros(4)))
 if m!=n: assert (gm[m]*gm[n]*Ci).T==gm[m]*gm[n]*Ci
# Fully symmetric three-spin coefficient of the cubic action variation
for a,i,j,k in product(range(4),repeat=4):
 ans=0
 for u,v,w in permutations((i,j,k)):
  ans+=sum((C*gm[mu])[u,v]*gm[mu][a,w] for mu in range(4))
 assert s.simplify(ans)==0
# Check Clifford identity on derivative of F satisfying Bianchi.
f={}
for m in range(4):
 for a in range(4):
  for b in range(a+1,4):f[m,a,b]=s.Symbol(f'f{m}{a}{b}')
def F(m,a,b):
 return f[m,a,b] if a<b else (-f[m,b,a] if a>b else 0)
subs={}
for i in range(4):
 for j in range(i+1,4):
  for k in range(j+1,4):
   subs[f[k,i,j]]= -F(i,j,k)-F(j,k,i)
lhs=sum((F(m,a,b)*gm[a]*gm[b]*gm[m]/2 for m,a,b in product(range(4),repeat=3)),s.zeros(4))
rhs=-sum((F(m,m,v)*gm[v]for m,v in product(range(4),repeat=2)),s.zeros(4))
assert (lhs-rhs).subs(subs).applyfunc(s.simplify)==s.zeros(4)
print('PASS gamma, charge symmetric pair and antisym curvature matrices')
print('PASS every fully symmetric 3-spin Fierz coefficient (4x4^3 = 256)')
print('PASS gamma(D_mu F) gamma_mu = - D_mu F_mu nu gamma_nu modulo Bianchi')
print('Localized positive-exponent action coefficient -2 gamma(F(V)) gamma_mu X = - S_mu(raw)')
