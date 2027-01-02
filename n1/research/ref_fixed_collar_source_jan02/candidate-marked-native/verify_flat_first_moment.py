"""Exact spin/color first endpoint moment algebra and first-jet Grassmann symbol."""
import sympy as S
from itertools import product
exec(open('verify_flat_constant_fierz.py').read().split('checks=0')[0])
Gamma=S.diag(1,1,-1,-1)
H0=-Gamma
# H and S left/right moments of flat translation kernels.
# Check exact derivative series moment reductions for every direction pair.
checks=0;L={};R={}
for mu,j in product(range(4),repeat=2):
    δ=int(mu==j)
    K0=Gamma*g[mu]
    KL=δ*Gamma*(S.eye(4)+g[mu])/2
    KR=δ*Gamma*(-S.eye(4)+g[mu])/2
    HL=-Gamma*g[j];HR=Gamma*g[j]
    assert H0*K0+K0*H0==S.zeros(4);checks+=1
    assert H0*HL+HL*H0==S.zeros(4);checks+=1
    DL=-(HL*K0+H0*KL+KL*H0)/256
    DR=-(K0*HR+H0*KR+KR*H0)/256
    # f(s0)=16, f'(s0)=2048 exact.
    PL=C*Gamma*(KL/2+64*H0*DL)
    PR=C*Gamma*(KR/2+64*H0*DR)
    L[mu,j]=C*(δ*g[mu]+g[j]*g[mu])/4
    R[mu,j]=C*(δ*g[mu]-g[mu]*g[j])/4
    assert PL==L[mu,j] and PR==R[mu,j];checks+=2
    # ad^T=-ad so full skew implies spin right moment transpose left.
    assert PR==PL.T;checks+=1
# First jet coefficient: lambda_(site) -> lambda0 + a displacement_j xi_j.
# Index 0..11 = base; (j+1)*12 .. = derivative species, all independent odd.
for alpha in range(4):
    out={}
    for mu,j,a in product(range(4),range(4),range(3)):
        ML=S.kronecker_product(L[mu,j],ad[a])
        MR=S.kronecker_product(R[mu,j],ad[a])
        for p,q in product(range(12),repeat=2):
            for sp in range(4):
                u=sp*3+a
                if not g[mu][alpha,sp]:continue
                for v,w,M in [((j+1)*12+p,q,ML[p,q]),(p,(j+1)*12+q,MR[p,q])]:
                    if not M or len({v,w,u})<3:continue
                    idx=[v,w,u];key=tuple(sorted(idx));sg=(-1)**sum(x>y for k,x in enumerate(idx) for y in idx[k+1:])
                    out[key]=out.get(key,0)-sg*M*g[mu][alpha,sp]/2
    out={k:S.simplify(v) for k,v in out.items() if S.simplify(v)}
    print('alpha',alpha,'nonzero first-jet monomials',len(out))
    if out:
        k=sorted(out)[0];print('first witness (jet=0 base; jet j+1 derivative j)',[(i//12,(i%12)//3,i%3) for i in k],out[k])
print('PASS',checks,'exact moment formulas and first jet enumeration.')
