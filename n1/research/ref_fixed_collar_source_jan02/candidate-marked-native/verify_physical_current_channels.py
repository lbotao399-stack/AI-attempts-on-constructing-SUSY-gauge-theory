import sympy as s
from itertools import combinations
I=s.I
g=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
e=s.eye(4); z4=s.zeros(4); p=s.diag(1,1,0,0); m=e-p
for mu in range(4):
 assert g[mu].H==g[mu]
 for nu in range(4): assert g[mu]*g[nu]+g[nu]*g[mu]==(2*e if mu==nu else z4)
pairs=list(combinations(range(4),2))
G=s.Matrix.hstack(*[2*g[r]*g[t] for r,t in pairs])
gam=s.Matrix.hstack(*g)
J1=s.Matrix.vstack(*[s.Matrix.hstack(*[2*g[r]*g[t]*g[mu] for r,t in pairs]) for mu in range(4)])
J2=s.Matrix.vstack(*[s.Matrix.hstack(*[2*g[mu]*g[r]*g[t] for r,t in pairs]) for mu in range(4)])
Ptr=gam.H*gam/4
Ptl=s.eye(16)-Ptr
assert J2==gam.H*G
assert gam*J1==s.zeros(4,24)
assert G*G.H==24*e
assert J1*J1.H==32*Ptl
assert J2*J2.H==96*Ptr
assert J1*J2.H==s.zeros(16)
assert J1*G.H==s.zeros(16,4)
U=J1.H*J1/32; V=G.H*G/24; W=s.eye(24)-U-V
for P in [U,V,W]:assert P*P==P and P.H==P
assert U*V==s.zeros(24) and U*W==s.zeros(24) and V*W==s.zeros(24)
assert (U.trace(),V.trace(),W.trace())==(12,4,8)

cin=s.diag(*([1,1,0,0]*6)); cout=s.diag(*([1,1,0,0]*4))
assert G*cin==p*G
assert J1*cin==(s.eye(16)-cout)*J1
assert J2*cin==(s.eye(16)-cout)*J2
for P in [U,V,W]: assert P*cin==cin*P
z1=2+I; z2=3-I; blind=W*(s.eye(24)+s.Matrix(24,24,lambda r,c: (r-2*c)%3)*U)
Z=z1*U+z2*V+blind
assert s.simplify(J1*Z-z1*J1)==s.zeros(16,24) and s.simplify(J2*Z-z2*J2)==s.zeros(16,24)
assert s.simplify(G*Z-z2*G)==s.zeros(4,24)
assert s.simplify(p*G*Z-z2*p*G)==s.zeros(4,24) and s.simplify(m*G*Z-z2*m*G)==s.zeros(4,24)
testz=1+2*I; testy=3-I
assert s.simplify(-I*(testz*J1+testy*J2)*Z-(-I*testz*z1)*J1-(-I*testy*z2)*J2)==s.zeros(16,24)
# Distinct chiral channel amplitudes, including the output chirality flip.
Zc=U*(2*cin+3*(s.eye(24)-cin))+V*(5*cin+7*(s.eye(24)-cin))+W
assert J1*Zc==(3*cout+2*(s.eye(16)-cout))*J1
assert J2*Zc==(7*cout+5*(s.eye(16)-cout))*J2
assert G*Zc==(5*p+7*m)*G
print("PASS exact 24 strength species, 16 Euclidean current rows: traces/ranks 12+4+8, both Gram identities, orthogonal channels, RowsRead -i factor, both chiral contacts")
