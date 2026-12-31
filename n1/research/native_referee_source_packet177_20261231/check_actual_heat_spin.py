import sympy as s
I=s.I
G=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=s.diag(1,1,-1,-1)
R=G[3]*C
E=s.eye(4)
z=s.zeros(4)
check=0
def eq(a,b):
 global check
 assert (a-b).applyfunc(s.simplify)==s.zeros(*a.shape)
 check+=1
eq(R.T,-R); eq(R**2,-E); eq(s.conjugate(R),R)
eq(-R*C*R.H,C)
assert s.trace(C)==0; check+=1
for j,g in enumerate(G):
 eq(g.H,g); eq(g*g,E)
 for sign in (-1,1):
  P=(E+sign*g)/2
  eq(P*P,P);eq(P.H,P)
  Q=(E+sign*(-1 if j==3 else 1)*g)/2
  eq(-R*(-C*P)*R.H,-C*Q)
Pminus=(E-G[3])/2; Pplus=(E+G[3])/2
eq(R*Pminus,C*Pminus);eq(R*Pplus,-C*Pplus)
# actual author nearest-neighbor Wilson block, seam ±1:
for j,g in enumerate(G):
 for seam in (-1,1):
  F=seam*C*(g-E)/2; B=seam*C*(-g-E)/2
  eq(F.H,B)
print('PASS',check,'exact author spin heat-crossing identities')
# Literal Paper.Symmetry.chargeConj, distinct from chirality C above.
Ct=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
J=-Ct*C
S=Ct*G[3]
eq(J.T,-J); eq(J*J,-E); eq(J*R,R*J)
eq(J*R,S); eq(R.T*J*R,J); eq(S.T*Ct*S,-Ct)
Pp=(E+C)/2; Pm=(E-C)/2
eq(R*Pp,Pm*R); eq(R*Pm,Pp*R)
print('PASS',check,'including actual charge conjugation/initial-final pair reflection')
# Literal cut=P moved to positive-half exit P-1, no spatial change.
for N in range(4,202,2):
 P=N//2
 for x in range(N):
  site=lambda v: -1 if v==P else 1
  old=-1 if x==P else 1
  desired=-1 if x==P-1 else 1
  assert old*site(x)*site((x+1)%N)==desired
  check+=1
print('PASS',check,'including actual seam relocation, N=4...200')
