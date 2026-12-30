import sympy as S
from itertools import product, permutations
I=S.I
sigma1=S.Matrix([[0,1],[1,0]]);sigma2=S.Matrix([[0,-I],[I,0]]);sigma3=S.diag(1,-1)
J=S.Matrix([[0,1],[-1,0]])
pa=(sigma1,sigma2,sigma3);sig=tuple(I*p for p in pa)+(S.eye(2),)
L=[s*J for s in sig];Lb=[-J*s.H for s in sig];P=[s*J for s in pa];M=[-J*s.T for s in sig]
for p in P: assert sum((L[m]*p*M[m] for m in range(4)),S.zeros(2))==S.zeros(2)
for m,n in product(range(4),repeat=2):
 assert L[m]*Lb[n]+L[n]*Lb[m]==2*int(m==n)*S.eye(2)
# Independent polynomial derivative via Taylor as rational series, retain only degree 0..3.
x=S.symbols('x0:4');y=list(x);y[3]+=1
u=2*x[3]+sum(z*z for z in x)
def truncate(p):
 return S.Add(*(t for t in S.expand(p).as_ordered_terms() if S.Poly(t,*x).total_degree()<=3))
inv=truncate(1-u+u*u-u**3)
log=truncate((u-u*u/2+u**3/3)/2)
ders={}
for a,b in product(range(4),repeat=2):
 poly=S.Poly(truncate(y[a]*y[b]*inv-int(a==b)*log),*x)
 for m,r in product(range(4),repeat=2):
  counts=[0]*4;counts[m]+=2;counts[r]+=1
  ders[m,r,a,b]=poly.coeff_monomial(tuple(counts))*S.prod(S.factorial(c) for c in counts)
# direct ordered exterior 4-form with two fixed SS columns; coefficient det monomial
eps=lambda a,b,c:S.LeviCivita(a,b,c)
u=S.Matrix([p[0,0] for p in P]);v=S.Matrix([p[0,1] for p in P]);ell=u.cross(v)
assert ell==S.Matrix([I,1,0])
f={(r,n):S.Matrix.vstack(sig[r][0,:],sig[n][0,:]).det() for r,n in product(range(4),repeat=2)}
# f13/f24 selfduality and other entries check
for r,n in product(range(4),repeat=2):
 assert f[r,n]==sum(S.LeviCivita(r,n,a,b)*f[a,b]/2 for a,b in product(range(4),repeat=2))
# Compute first SC vectors directly, second via inverse Green. Evaluate det in explicit 4x4 zero-mode column arrangement, not cofactor.
sum_mu=[]
for m in range(4):
 accum=0
 for r,n,la,ka in product(range(4),repeat=4):
  d=ders[m,r,la,ka]
  if not d or not f[r,n]:continue
  for a,b,c in permutations(range(3)):
   er=(L[m]*P[a]*M[m])[0,:]
   tr=(Lb[la]*L[n]*P[b]*M[ka])[0,:]
   # Direct wedge: e1 (SC), occupied SS u,v encoded as first two rows in cubic wedge.
   # Exterior e∧η1∧η2∧response_SC; coefficient color cofactor formed from literal 2x2 minor excluding c.
   others=[z for z in range(3) if z!=c]
   # direct color ordering a,b in kernel is epsilon(c,a,b); cubic has separate cofactor orientation.
   color=S.Matrix([[u[others[0]],v[others[0]]],[u[others[1]],v[others[1]]]]).det()*(-1)**c
   wedge=S.Matrix([[0,0,er[0],er[1]],[1,0,0,0],[0,1,0,0],[0,0,tr[0],tr[1]]]).det()
   accum+=d*f[r,n]*eps(c,a,b)*color*wedge
 sum_mu.append(S.simplify(accum))
assert sum_mu==[-32,-32,48,-48],sum_mu
assert sum(sum_mu)==-64
print("PASS exact independent cubic Taylor and direct ordered four-form: by mu",sum_mu,"total",sum(sum_mu))
# Independent Laplacian identity for C: -Delta[1/8(y_l y_k/r²−δ log r)]= y_l y_k/r^4.
R2=sum(z*z for z in x)
for a,b in [(0,0),(0,1),(3,3)]:
 C=(x[a]*x[b]/R2-int(a==b)*S.log(R2)/2)/8
 assert S.simplify(-sum(S.diff(C,z,2) for z in x)-x[a]*x[b]/R2**2)==0
print("PASS independent distribution singular free convolution normalization away coincidence")
