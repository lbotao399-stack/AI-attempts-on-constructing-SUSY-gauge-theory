"""Exact 12-generator constant-field zeroth-moment cancellation."""
import sympy as S
from itertools import product
I=S.I
g=[S.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   S.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   S.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   S.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=S.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
pauli=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
ad=[S.Matrix(3,3,lambda c,b:S.trace(pauli[c]*(I*pauli[a]*pauli[b]-pauli[b]*I*pauli[a]))/2) for a in range(3)]
checks=0
for alpha in range(4):
    out={}
    for mu,a in product(range(4),range(3)):
        # exact constant endpoint sum of actual pairSlope = C gamma_mu ad/2
        M=S.kronecker_product(C*g[mu],ad[a])/2
        for p,q in product(range(12),repeat=2):
            if not M[p,q]:continue
            for spin in range(4):
                r=spin*3+a
                if not g[mu][alpha,spin] or len({p,q,r})<3:continue
                idx=[p,q,r];key=tuple(sorted(idx))
                sg=(-1)**sum(u>v for j,u in enumerate(idx) for v in idx[j+1:])
                out[key]=out.get(key,0)-sg*M[p,q]*g[mu][alpha,spin]/2
                checks+=1
    assert all(S.simplify(v)==0 for v in out.values())
    print('alpha',alpha,'distinct candidate monomials',len(out),'all coefficients exactly zero')
print('PASS',checks,'exact ordered summands in the constant-field zeroth-moment Fierz cancellation.')
CG=[C*G for G in g]
assert all(H.T==H for H in CG)
tensors=0
for alpha,s,t,u in product(range(4),repeat=4):
    val=sum(CG[mu][s,t]*g[mu][alpha,u]+CG[mu][t,u]*g[mu][alpha,s]+CG[mu][u,s]*g[mu][alpha,t] for mu in range(4))
    assert S.simplify(val)==0
    tensors+=1
print('PASS',tensors,'exact spin-tensor cyclic Fierz entries.')
