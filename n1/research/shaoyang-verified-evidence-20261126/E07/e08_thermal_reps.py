"""Exact coherent-projector checks for the authenticated E01 A3 and O_T sources."""
import sympy as s
from itertools import permutations, product
I=s.I
p=s.Matrix([[0,1],[1,0]])
q=s.Matrix([[0,-I],[I,0]])
r=s.diag(1,-1)
g=[s.kronecker_product(p,a) for a in (p,q,r)]+[s.kronecker_product(q,s.eye(2))]
C=g[0]*g[2]
G=C*g[0]
X=[s.Matrix.hstack(*[(g[0]-sigma*s.eye(4)).nullspace()[i] for i in range(2)]) for sigma in (1,-1)]
assert G.T==G
assert X[0].T*G*X[0]==s.zeros(2)
assert X[1].T*G*X[1]==s.zeros(2)
assert (X[0].T*G*X[1]).det()!=0
coef={}
for abc in permutations(range(3)):
 a,b,c=abc
 sign=(-1)**sum(abc[i]>abc[j] for i in range(3) for j in range(i+1,3))
 for sa,sb,sc in product(range(2),repeat=3):
  B=X[sa].T*G*X[sb]; H=g[0]*X[sc]
  for u,v,w in product(range(2),repeat=3):
   inds=(4*a+2*sa+u,4*b+2*sb+v,4*c+2*sc+w)
   odd=sum(inds[i]>inds[j] for i in range(3) for j in range(i+1,3))
   for h in range(4):
    k=(h,tuple(sorted(inds)))
    coef[k]=coef.get(k,0)+sign*(-1)**odd*B[u,v]*H[h,w]
coef={k:s.simplify(v) for k,v in coef.items() if v!=0}
hist={i:0 for i in range(4)}
for (h,inds),v in coef.items():
 hist[sum(ind%4<2 for ind in inds)]+=1
assert hist=={0:0,1:36,2:36,3:0}
print('Same-eigenvalue C gamma0 blocks zero; opposite blocks full rank.')
print('Physical color-epsilon O_T, exterior coefficients by number of P+ legs:',hist)
print('First coefficient:',next(iter(sorted(coef.items()))))
# Choose Darboux Grassmann columns with X_+^T C X_- = I.
X[1] = X[1]*(X[0].T*C*X[1]).inv()
assert X[0].T*C*X[1]==s.eye(2)
# X_+ columns create, X_- annihilate. All epsilon terms use distinct colors,
# therefore antinormal ordering incurs no lower-degree contraction.
def apply(state, mode, create):
 if (mode in state)==create:return None
 return tuple(sorted((*state,mode))) if create else tuple(q for q in state if q!=mode), (-1)**sum(q<mode for q in state)
def ot_output(h, local_pair):
 out={}
 for a,b,c in permutations(range(3)):
  abc=(a,b,c)
  eps=(-1)**sum(abc[i]>abc[j] for i in range(3) for j in range(i+1,3))
  for sa,sb,sc in product(range(2),repeat=3):
   B=X[sa].T*G*X[sb]
   H=g[0]*X[sc]
   for i,j,k in product(range(2),repeat=3):
    fac=eps*B[i,j]*H[h,k]
    if not fac:continue
    for color in range(3):
     st=(2*color,2*color+1) if local_pair else (2*color, 6+2*color);v=fac
     for aa,ss,ii in ((c,sc,k),(b,sb,j),(a,sa,i)):
      p=apply(st,2*aa+ii,ss==0)
      if p is None:break
      st,sgn=p;v*=sgn
     else:
      out[st]=out.get(st,0)+v
 return {k:s.simplify(v) for k,v in out.items() if v}
vac_pair=[ot_output(h, True) for h in range(4)]
assert not any(vac_pair)
outs=[ot_output(h, False) for h in range(4)]
assert all(outs)
assert all(all(len(state)==3 and state[-1]>=6 for state in row) for row in outs)
print('O_T on local spin-singlet pair: exactly zero (four spin rows).')
print('O_T on parallel-transported separated pair (at link identity), exact nonzero coordinate per spin:',[next(iter(sorted(row.items()))) for row in outs])
