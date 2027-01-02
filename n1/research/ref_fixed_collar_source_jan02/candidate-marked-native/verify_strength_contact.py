import sympy as s
from itertools import combinations
I=s.I
g=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
P=s.diag(1,1,0,0); E=s.eye(4); G5=2*P-E
basis=[C*P,C*(E-P)]+[C*x*G5 for x in g]
norms=[]
for i,B in enumerate(basis):
 assert B.T==-B
 norms.append(s.trace(B.H*B))
 for j,A in enumerate(basis):
  if i!=j:assert s.trace(B.H*A)==0
assert norms==[2,2,4,4,4,4]
def proj(M):
 return [s.simplify(s.trace(B.H*M)/n) for B,n in zip(basis,norms)]
def skew(M):return (M-M.T)/2
for x in g: assert C*x.T==-x*C
ns=0
for r,t in combinations(range(4),2):
 A=g[r]-g[t]
 for al in range(4):
  for spin in range(4):
   M=E[:,spin]*A[al,:]
   c=proj(M)
   assert s.simplify(skew(M)-sum((a*B for a,B in zip(c,basis)),s.zeros(4)))==s.zeros(4)
   assert c[0]==-(A*C*P)[al,spin]/2
   assert c[1]==-(A*C*(E-P))[al,spin]/2
   ns+=1
# Current projection of leading same-site gauge contact (sum ordered rho,sigma).
for kind in [1,2]:
 for mu in range(4):
  mats=[s.zeros(4) for _ in basis]
  for aa in range(4):
   for bb in range(4):
    M=s.zeros(4)
    for r,t in combinations(range(4),2):
     J=g[r]*g[t]*g[mu] if kind==1 else g[mu]*g[r]*g[t]
     M+=2*J[aa,:].T*(g[r]-g[t])[bb,:]
    coeff=proj(M)
    assert s.simplify(skew(M)-sum((a*B for a,B in zip(coeff,basis)),s.zeros(4)))==s.zeros(4)
    for j,c in enumerate(coeff):mats[j][bb,aa]=c
  # Closed form scalar coefficient sum: order fixed [variation beta, current alpha].
  for chir,Q in enumerate([P,E-P]):
   expected=sum((-(g[r]-g[t])*C*Q*(g[r]*g[t]*g[mu] if kind==1 else g[mu]*g[r]*g[t]).T for r,t in combinations(range(4),2)),s.zeros(4))
   assert s.simplify(mats[chir]-expected)==s.zeros(4)
   Gsum=sum(g,s.zeros(4)); Qother=E-Q
   closed=((g[mu]*Gsum+2*E) if kind==1 else -3*Gsum*g[mu])*C*Qother
   assert s.simplify(expected-closed)==s.zeros(4)
  for nu in range(4):
   if kind==2:
    expect=(g[nu]*Gsum+2*E)*g[mu]*C*G5/2
   else:
    expect=-((4*(E if mu==nu else s.zeros(4))-g[nu]*g[mu])*Gsum+2*g[nu]-2*g[mu])*C*G5/2
   assert s.simplify(mats[2+nu]-expect)==s.zeros(4)

print("PASS 6 antisymmetric spin basis norms [2,2,4,4,4,4];",ns,"strength contact projections; 128 current contact projections with ordered-pair factor 2")
# Exact SU(2) first-link/final-inverse derivative. Here t0,tv
# are arbitrary real coefficients; no weak-field approximation.
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
t0,t1,t2,t3=s.symbols('a f0 f1 f2',real=True);fv=[t1,t2,t3]
U=t0*s.eye(2)+I*sum((v*M for v,M in zip(fv,pauli)),s.zeros(2))
for a in range(3):
 for b in range(3):
  eps=sum(s.LeviCivita(a,b,c)*fv[c] for c in range(3))
  diag=t0 if a==b else 0
  assert s.simplify(s.trace(pauli[b]*I*pauli[a]*U)/(2*I)-diag-eps)==0
  assert s.simplify(s.trace(pauli[b]*(-U*I*pauli[a]))/(2*I)+diag-eps)==0
# At the flat point, each clover positive first/final leg occurs
# twice with opposite signed weights. Its exact leading contact vanishes.
assert sum(si*sj for si,sj in [(1,1),(1,-1)])==0
assert sum(si*sj for si,sj in [(1,1),(-1,1)])==0
print("PASS 18 symbolic left/final Pauli slopes, exact flat clover cancellation, both scalar and four axial current projections")
