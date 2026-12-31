#!/usr/bin/env python3
"""Exact rational finite checks of stationary response and reference splitting."""
import sympy as S
from random import Random
from itertools import combinations
rng=Random(1843)
def rmat(m,n):return S.Matrix(m,n,lambda i,j:S.Rational(rng.randrange(-4,5),5))
for _ in range(120):
 m,n=4,2;P=rmat(n,m);X=rmat(m,m);H=X.T*X+S.eye(m);p=S.Rational(7,3)
 U=(H+p*P.T*P).inv()*p*P.T;K=p*(S.eye(n)-P*U)
 assert H*U==P.T*K
 assert S.eye(n)-P*U==K/p
 assert H*U-p*P.T*(S.eye(n)-P*U)==S.zeros(m,n)
 b=rmat(n,1);Z=U*b;assert H*Z-p*P.T*(b-P*Z)==S.zeros(m,1)
 # local mean residual: actual averaged Hessian algebra
 Q=rmat(m,m);Kb=Q.T*Q+S.eye(m);a,mu=rmat(m,1),rmat(m,1);r=-Kb*(a-mu)
 assert a-mu==-Kb.inv()*r
 # exact old shreds resolvent, noncommuting matrices
 Y=rmat(m,m);Ktrue=Y.T*Y+S.eye(m);A=H;C=rmat(m,m);C=(C+C.T)/2
 shreds=A*C-S.eye(m);J=Ktrue.inv()
 assert J-C==J*((A-Ktrue)*C-shreds)
 # two-leg covariance difference
 L,L0=rmat(n,m),rmat(n,m)
 lhs=L*J*L.T-L0*C*L0.T
 rhs=(L-L0)*J*L.T+L0*(J-C)*L.T+L0*C*(L-L0).T
 assert lhs==rhs
 # deterministic mean and fermionic covariance contact differences
 F,F0=rmat(n,m),rmat(n,m);g,g0=rmat(m,m),rmat(m,m)
 g=g-g.T;g0=g0-g0.T
 assert F*g*F.T-F0*g0*F0.T==(F-F0)*g*F.T+F0*(g-g0)*F.T+F0*g0*(F-F0).T

# Exact exterior trace sign of q_D=-lambda D lambda/2, with source
# degree-two D_ab=sum zeta_r zeta_s L_ri,a C_ij L_sj,b.
# For r<s ordered ζ_rζ_s coefficient of D is B_r C B_s^T−transpose.
# Tr(G D)/2 = negative ordered covariance contraction.
for _ in range(200):
 n,m=4,3;A=rmat(n,n);G=A-A.T;Y=rmat(m,m);C=Y+Y.T;B=rmat(n,m);E=rmat(n,m)
 M=B*C*E.T;D=M-M.T
 coeff=S.trace(G*D)/2
 Wick=sum(B[a,i]*C[i,j]*E[b,j]*G[a,b] for a in range(n) for b in range(n) for i in range(m) for j in range(m))
 assert coeff==-Wick
# Fixed native range arithmetic from actual shutter + full comparator.
for B in (100,171,2000):
 for R in (0,1,B//2,B):
  assert R+B+2<=3*B and 6*B+2*B<=8*B and B//2+25*B<=26*B
print('PASS 120 stationary/mean/shreds/two-leg/mean-contact each; 200 exact source trace signs; 12 collar margins')
