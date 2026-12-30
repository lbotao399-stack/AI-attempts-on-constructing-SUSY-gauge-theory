"""Exact H4 S/T tensor mixing constraints in repository gamma/C convention."""
import sympy as s,itertools
import anomaly_readers as A
def mat(x):return s.Matrix([[int(v.real)+s.I*int(v.imag) for v in row] for row in x])
G=[mat(x) for x in A.B.G];C=mat(A.CI);t=[g*C for g in G];GF=[G[a]*G[b] for a,b in A.PLANES]
zero=s.zeros(4);Traw=[[zero.copy() for p in range(6)] for mu in range(4)]
for p,(a,b) in enumerate(A.PLANES):Traw[a][p]=G[b];Traw[b][p]=-G[a]
for p in range(6):
 for mu in range(4):assert GF[p]*G[mu]-G[mu]*GF[p]==-2*Traw[mu][p]
 assert sum((G[mu]*GF[p]*G[mu] for mu in range(4)),s.zeros(4))==s.zeros(4)
 assert sum((G[mu]*Traw[mu][p] for mu in range(4)),s.zeros(4))==2*GF[p]
S={};T={};Bar={}
for b,a,d in itertools.product(range(2),range(2),range(2,4)):
 S[b,a,d]=s.Matrix(6,4,lambda p,sp:sum(t[mu][b,d]*(GF[p]*G[mu])[a,sp] for mu in range(4)))
 T[b,a,d]=s.Matrix(6,4,lambda p,sp:sum(t[mu][b,d]*Traw[mu][p][a,sp] for mu in range(4)))
for d in (2,3):
 Bar[d]=s.Matrix(6,4,lambda p,sp:2*(GF[p]*C)[d,2] if sp==3 else -2*(GF[p]*C)[d,3] if sp==2 else 0)
for b,a,d in itertools.product(range(2),range(2),range(2,4)):
 assert S[b,a,d]==S[a,b,d]
 assert (T[b,a,d]+T[a,b,d])/2==-S[b,a,d]/2
 assert (T[b,a,d]-T[a,b,d])/2==C[a,b]*Bar[d]/2
print('PASS exact S symmetric; T symmetric=-S/2, T antisymmetric=+epsilon_{alpha beta} barLambda/2 (raw c1=2), gamma trace S=0, T=2gamma(F)X, Clifford signs exact.')
# Independent free normalization/sign in the antisymmetric channel:
# Charges Eq.3 c1=2, Eq.4 c0=16 (κ=κ' chosen identically in both free kernels).
z=s.Matrix(s.symbols('z0:4',real=True));r=(z.T*z)[0];slash=sum((z[i]*G[i] for i in range(4)),s.zeros(4));X=-slash*C
H=-2*r*s.eye(4)+8*z*z.T
FF=s.Matrix(6,6,lambda p,q:0)
for p,(a,b) in enumerate(A.PLANES):
 for q,(c,d) in enumerate(A.PLANES):
  FF[p,q]=-int(b==d)*H[a,c]+int(b==c)*H[a,d]+int(a==d)*H[b,c]-int(a==c)*H[b,d]
Lam=s.Matrix(6,4,lambda p,sp:2*(GF[p]*C)[0,0] if sp==1 else -2*(GF[p]*C)[0,1] if sp==0 else 0)
for d in (2,3):
 n=3*sum(Bar[d][p,i]*FF[p,q]*X[i,j]*Lam[q,j] for p,q,i,j in itertools.product(range(6),range(6),range(4),range(4)))
 # Raw B2B1=-3/r^3; derivative = +18 t z/r^4. n has denominator r^5.
 assert s.expand(n-16*18*r*sum(t[mu][0,d]*z[mu] for mu in range(4)))==0
print('PASS exact free barLambda_dot Λ+=+16 ∂_{+dot}(B2 B1), negative B2B1 sign and positive raw charge normalization; T antisymmetric follows.')
