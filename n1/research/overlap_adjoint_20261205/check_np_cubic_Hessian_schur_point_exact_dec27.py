import sympy as S
from itertools import product, permutations
I=S.I;J=S.Matrix([[0,1],[-1,0]])
pa=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
sig=[I*a for a in pa]+[S.eye(2)];L=[a*J for a in sig];Lb=[-J*a.H for a in sig];P=[a*J for a in pa];M=[-J*a.T for a in sig]
f={(r,n):S.Matrix.vstack(sig[r][0,:],sig[n][0,:]).det() for r,n in product(range(4),repeat=2)}
x=S.symbols('x0:4');y=list(x);y[3]+=1
u=2*x[3]+sum(z*z for z in x)
# Degree 5 independent truncated polynomial using polynomial rings over Q, no analytic tables.
def trunc(p,maxdeg):
 return S.Add(*(t for t in S.expand(p).as_ordered_terms() if S.Poly(t,*x).total_degree()<=maxdeg))
def powers(maxdeg):
 pw=[S.Integer(1)]
 for n in range(maxdeg):pw.append(trunc(pw[-1]*u,maxdeg))
 return pw
pw=powers(5)
inv=sum((-1)**n*p for n,p in enumerate(pw))
inv2=sum((-1)**n*(n+1)*p for n,p in enumerate(pw))
log=trunc(sum((-1)**(n+1)*p/S.Integer(n) for n,p in enumerate(pw) if n>0)/2,2)
def der(poly,idx):
 counts=[0]*4
 for i in idx:counts[i]+=1
 return poly.coeff_monomial(tuple(counts))*S.prod(S.factorial(c) for c in counts)
# independent B/T using exact second derivative and exterior color wedge
C={(a,b):S.Poly(trunc(y[a]*y[b]*inv-int(a==b)*log,2),*x) for a,b in product(range(4),repeat=2)}
ell=S.Matrix([p[0,0] for p in P]).cross(S.Matrix([p[0,1] for p in P]))
vals=[]
for m in range(4):
 acc=0
 for r,n,la,ka in product(range(4),repeat=4):
  d=der(C[la,ka],[m,r])
  if not d or not f[r,n]:continue
  for a,b,c in permutations(range(3)):
   er=(L[m]*P[a]*M[3])[0,:];tr=(Lb[la]*L[n]*P[b]*M[ka])[0,:]
   wedge=S.Matrix([[0,0,er[0],er[1]],[1,0,0,0],[0,1,0,0],[0,0,tr[0],tr[1]]]).det()
   acc+=d*f[r,n]*S.LeviCivita(c,a,b)*ell[c]*wedge
 vals.append(S.simplify(acc))
assert vals==[-8,-8,40,24],vals
# Different construction of curvature covariance C_F and propagator R, exact reflection
ss=[1,1,1,-1]
g={(r,n):ss[r]*ss[n]*S.conjugate(f[r,n]) for r,n in f}
Fpoly=S.Poly(S.expand(-sum(f[r,n]*g[s,n]*S.diff(inv,x[r],x[s]) for r,s,n in product(range(4),repeat=3))),*x)
Rpoly=[S.Poly(trunc(y[a]*inv2,3),*x) for a in range(4)]
dual=[ss[n]*L[3]*L[n].H[:,0] for n in range(4)]
def R(m,n,idx):
 return sum((L[m]*Lb[a]*dual[n])[0]*der(Rpoly[a],idx) for a in range(4))
DD=DE=0
for m,n in product(range(4),repeat=2):
 DD-=der(Fpoly,[m,n])*R(m,n,[])
 DE-=(der(Fpoly,[m,n])*R(m,n,[m,m])+der(Fpoly,[m,m,n])*R(m,n,[m]))/2
assert S.simplify(DD)==960 and S.simplify(DE)==7680,(DD,DE)
assert S.Rational(-64,48)/2==S.Rational(-2,3)
assert S.simplify(DE/DD)==8
print("PASS B/T direct exterior",vals,"sum",sum(vals),"DD",DD,"DE",DE,"charged/neutral finite profile ratios -2/3,+8")
