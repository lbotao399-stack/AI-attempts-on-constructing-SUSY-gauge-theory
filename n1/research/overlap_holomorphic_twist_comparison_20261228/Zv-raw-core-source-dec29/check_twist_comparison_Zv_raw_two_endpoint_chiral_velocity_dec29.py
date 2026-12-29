import sympy as s
from itertools import product
I=s.I
J=s.Matrix([[0,1],[-1,0]])
C=s.diag(-J,J)
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
Z=s.zeros(2);E=s.eye(2)
gm=[Z.row_join(-I*p).col_join((I*p).row_join(Z)) for p in P]+[Z.row_join(E).col_join(E.row_join(Z))]
xi=s.Matrix([1,0,0,0])
dirs=[(-I,-1,0,0),(0,0,I,-1)]
rows=[(xi.T*C*g) for g in gm]
chi=[sum((v[i]*rows[i] for i in range(4)),s.zeros(1,4)) for v in dirs]
assert chi==[s.Matrix([[0,0,2,0]]),s.Matrix([[0,0,0,2]])]
for r in chi:
 for i,j in product(range(4),repeat=2):
  assert (xi.T*C*(gm[i]*gm[j]-gm[j]*gm[i])*C.inv()*r.T)[0]==0
def eps(a,b,c):
 if len({a,b,c})<3:return 0
 t=(a,b,c)
 return (-1)**sum(t[i]>t[j]for i in range(3)for j in range(i+1,3))
def addcoef(out,labels,c):
 if len(set(labels))!=len(labels):return
 key=tuple(sorted(labels)); sign=(-1)**sum(labels[i]>labels[j]for i in range(3)for j in range(i+1,3))
 out[key]=out.get(key,0)+sign*c
# arbitrary polarization v=A*n+B*m; chi same linear row.
A,B=s.symbols("A B")
vv=[A*dirs[0][j]+B*dirs[1][j]for j in range(4)]
r=A*chi[0]+B*chi[1]
out={};target={}
for a,b,c in product(range(3),repeat=3):
 for i,j,k in product(range(4),repeat=3):
  # two endpoints each 1/2; color differentiated adjoint entry f_{a c b}
  coef=eps(a,c,b)*sum(vv[mu]*rows[mu][i] for mu in range(4))*r[j]*r[k]
  addcoef(out,((i,a),(j,b),(k,c)),coef)
  addcoef(target,((i,a),(j,b),(k,c)),eps(a,b,c)*r[i]*r[j]*r[k])
out={k:s.expand(v)for k,v in out.items() if s.expand(v)!=0}
target={k:s.expand(v)for k,v in target.items() if s.expand(v)!=0}
assert out=={k:-v for k,v in target.items()}
print("chiral rows p_n,p_m:",chi)
print("fermion-clover variation zero exactly for each oriented plane")
print("two ordered endpoint gauge contacts coalesced = -X_v in units g² (g Q), all polarizations")
print("number of polarized cubic spin-color monomials",len(target))
