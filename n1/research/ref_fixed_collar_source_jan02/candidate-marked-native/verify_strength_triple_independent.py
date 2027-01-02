"""Independent Wick contraction by direct pairSlope bilinear matrix products (no census)."""
import sympy as S
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('verify_flat_witness_independent.py').read().split('for mu in [2,3]:')[0])
E0=S.sqrt(13)
# A=Gamma H-3, covariance = [1-(E0-3)A/4] C.
Gm=S.kronecker_product(S.eye(16),Gamma)
Cm=S.kronecker_product(S.eye(16),C)
As=Gm*H-3*S.eye(64)
Cov=Cm-(E0-3)*(As*Cm)/4
rows=[idx[x0,0],idx[x0,2],idx[xr,3]]
cv=[Cov[o,:] for o in rows]
total=0
for mu in range(4):
    y=adv(x0,mu);K=S.MutableSparseMatrix(64,64,{})
    for s in range(4):
        for t in range(4):
            K[idx[x0,s],idx[y,t]]=Gamma[s,s]*(-int(s==t)+G[mu][s,t])/2
            K[idx[y,s],idx[x0,t]]=Gamma[s,s]*(int(s==t)+G[mu][s,t])/2
    DP=(Dp*K*Dm+Dm*K*Dp)/(8*E0)
    M=S.kronecker_product(S.eye(16),C*Gamma)*DP
    for a in range(3):
        i,j=[u for u in range(3) if u!=a]
        # ordered external colors 0,1,2 and final turn color a.
        sgn=(-1)**sum(x>y for k,x in enumerate([i,j,a]) for y in [i,j,a][k+1:])
        ad=S.Matrix(3,3,lambda c,b:S.trace(pauli[c]*(I*pauli[a]*pauli[b]-pauli[b]*I*pauli[a]))/2)
        pairterm=(cv[i]*M*cv[j].T)[0]*ad[i,j]
        turn=sum(G[mu][0,sp]*cv[a][idx[x0,sp]] for sp in range(4))
        total+=sgn*pairterm*turn
total=S.simplify(total)
assert S.simplify(total-(1+I)*(39-11*E0)/208)==0
print('Independent direct pairSlope Wick contraction',total)
print('PASS exact three-strength-compatible flat lambda detector')
