"""Independent symbolic direct-entry witness, plus real seam repeat embedding identities."""
import sympy as S
from itertools import product
I=S.I
G=[S.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   S.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   S.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   S.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
Gamma=S.diag(1,1,-1,-1);C=S.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
pauli=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
# Actual ad source definition, not Levi-Civita assumption.
ad=S.Matrix(3,3,lambda c,b:S.trace(pauli[c]*(I*pauli[1]*pauli[b]-pauli[b]*I*pauli[1]))/2)
assert ad[0,2]==-2 and ad[2,0]==2
sites=list(product(range(2),repeat=4));x0=(0,0,0,0);xr=(0,0,0,1)
def adv(x,mu):return tuple((u+int(i==mu))%2 for i,u in enumerate(x))
slots=list(product(sites,range(4)));idx={p:j for j,p in enumerate(slots)}
# Direct entry definitions, no block kron from the first checker.
H=S.MutableSparseMatrix(64,64,{})
for x,s in slots:
    H[idx[x,s],idx[x,s]]=3*Gamma[s,s]
    for mu in range(4):
        y=adv(x,mu);sgn=(-1 if x[mu]==1 else 1)
        for t in range(4):
            H[idx[x,s],idx[y,t]]+=Gamma[s,s]*sgn*G[mu][s,t]
assert H*H==13*S.eye(64)
Dp=S.eye(64)+H/S.sqrt(13);Dm=S.eye(64)-H/S.sqrt(13)
# Dp,Dm above are twice the positive and negative projectors.
p=idx[x0,0];r=idx[xr,1]
total=0
for mu in [2,3]:
    y=adv(x0,mu);K=S.MutableSparseMatrix(64,64,{})
    for s in range(4):
        for t in range(4):
            # K is H derivative with color ad factored off, actual T' and star sign.
            K[idx[x0,s],idx[y,t]]=Gamma[s,s]*(-int(s==t)+G[mu][s,t])/2
            K[idx[y,s],idx[x0,t]]=Gamma[s,s]*(int(s==t)+G[mu][s,t])/2
    DP=(Dp*K*Dm+Dm*K*Dp)/(8*S.sqrt(13))
    J=S.kronecker_product(S.eye(16),C*Gamma)
    M=J*DP
    forward=S.simplify(M[p,r]*ad[0,2]);reverse=S.simplify(M[r,p]*ad[2,0])
    term=S.simplify((forward-reverse)*G[mu][0,2]/2)
    print(mu,'pair entries',forward,reverse,'ordered witness term',term)
    total+=term
assert S.simplify(total-3/(26*S.sqrt(13)))==0
print('Independent witness',S.simplify(total))
# Exact 1D integer sign repeat map for all tested odd r, inverse seam and local compression.
checks=0
for r0 in [1,3,5,7,9,11,13]:
    N=2*r0
    T=S.zeros(N);B=S.zeros(N,2)
    for x in range(N):
        T[x,(x+1)%N]=(-1 if x==r0 else 1)
        z=-1 if x>r0 else 1
        B[x,x%2]=z*(-1)**(x//2)
    T2=S.Matrix([[0,1],[-1,0]])
    assert T*B==B*T2;checks+=1
    assert B.T*B==r0*S.eye(2);checks+=1
    E=S.zeros(N);E[0,1]=1
    assert B.T*E*B==S.Matrix([[0,1],[0,0]]);checks+=1
    # Tensor four such maps without building giant 4D matrices:
    # B_4D^T B_4D=r0^4 I, R=B_4D/r0^2, compress E_e by r0^-4.
    assert B[0,0]==1 and B[1,1]==1;checks+=1
print('PASS',checks,'exact 1D seam repeat/local compression checks; 4D tensor normalization is analytic.')
