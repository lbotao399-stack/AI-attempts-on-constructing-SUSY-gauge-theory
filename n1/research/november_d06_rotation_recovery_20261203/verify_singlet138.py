#!/usr/bin/env python3
"""Finite noncommuting X/T and CAR force quadrature; no cutoff/physical gap test."""
from pathlib import Path
from hashlib import sha1
from collections import Counter
import sympy as S
h=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
rel=['physical_tangent135.md','flip117.md','electric_fsum_lead113.md','ward127.md','instantaneous_window137.md','propagated_short137.md','relative_poisson137.md']
hs=['5ce06f93e14920da28523e5bf823a72d3ac6d4fa','2f262908c32852321d5754cd941755124641bc73','1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b','b2632951aa62365ef79267b0f9095ae3464ac8be','16cf5d7f282cb7628dad59de43e33822b77a3940','b4811570ede8878ce9fef37165e70deb24cce694','e732279fef55e70e34c67af5a9b82a6676ac15c4']
pins=[(scope/n,x) for n,x in zip(rel,hs)]+[(Path('n1/research/continuum_20261124/all_slab_majorana_transfer.md'),'e43f6139774cd87ca54f764fa8f9705667c8726c'),(Path('n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md'),'75324f1cb1179284b54652d2eb2dc8f16e2087a5')]
roots=([h.parents[2]] if h.name==scope.name else [h.parent/'r137_leads/replay_repo'])
for p,x in pins:
    b=(roots[0]/p).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()==x,p
cnt=Counter(source_pins=len(pins))
Q=S.Rational
def rot(a,b,p,r):
    M=S.eye(4); M[a,a]=M[b,b]=p; M[a,b]=-r; M[b,a]=r
    return M
b=S.kronecker_product(S.eye(2),S.Matrix([[0,1],[0,0]]))
P=S.kronecker_product(S.diag(1,2),S.Matrix([[0,-1],[1,0]]))
k=S.diag(1,1,2,2)
assert k*P==P*k and k*b==b*k and k*b.T==b.T*k
assert b.T*b+b*b.T==S.eye(4)
U=rot(0,2,Q(3,5),Q(4,5))*rot(1,3,Q(12,13),Q(5,13))
M=rot(0,2,Q(8,17),Q(15,17))*rot(1,3,Q(7,25),Q(24,25))
for d in ([6,2,5,3],[7,5,6,8],[5,5,5,3],[5,4,4,3]):
    E=S.diag(*d); J=k.inv()*U*E*M.T; C=J*J.T; X=k*C*k; Y=J.T*k; T=Y*Y.T
    assert X==U*E**2*U.T and T==M*E**2*M.T and Y*U==M*E
    assert J*J.T!=J.T*J
    for i,j in [(0,2),(2,0),(0,0),(2,2)]:
        c=(Q(d[i],d[j])+Q(d[j],d[i]))/2
        def calc(o):
            D=(J.inv()*o*J-J.T*o*J.T.inv())/2
            assert Y.T*(2*D)*Y==o*X-X*o
            # On actual P this is the native site coefficient Hessian first jet.
            if o==P: assert D==D.T
            A=U.T*o*U; B=M.T*D*M
            for m in (1,3):
                assert 2*Q(d[m],d[i])*B[m,i]==(1-Q(d[m],d[i])**2)*A[m,i]
                cnt['leg']+=1
            def G(Z,s):
                return sum(Q(d[m]**2,d[i]*d[j])**s * Z[m,j]*Z[m,i] for m in (1,3))
            g=[G(A,s) for s in range(10)]; f=[G(B,s) for s in range(10)]
            for s in range(1,9):
                assert g[s-1]-2*c*g[s]+g[s+1]==4*f[s]
                cnt['second_difference']+=1
            return g,f
        gp,fp=calc(P); g1,f1=calc(b); g2,f2=calc(b.T)
        assert g1[0]+g2[0]==int(i==j)
        for n in range(1,9):
            for g,f,w0,w1 in [(gp,fp,-1,c),([a+bv for a,bv in zip(g1,g2)],[a+bv for a,bv in zip(f1,f2)],1,1)]:
                w=[w0,w1]
                for s in range(1,n+1): w.append(2*c*w[s]-w[s-1])
                end=w[n+1]*g[n]-w[n]*g[n+1]
                pieces=4*sum(w[s]*f[s] for s in range(1,n+1))
                assert w[1]*g[0]-w[0]*g[1]==pieces+end
                if w[0]==1 and i!=j:
                    assert -g[1]==pieces+end
                    cnt['strict_CAR_sign']+=1
                if c==1: assert all(w[s]==(1 if w[0]==1 else 2*s-1) for s in range(n+2))
                cnt['finite_boundary']+=1
for theta in (Q(1),Q(25,16),Q(16,9)):
    for q in (Q(1,100),Q(1,10),Q(1,4)):
        for n in range(1,15):
            u=theta*q; factor=4*S.sqrt(theta)*q/(1-q)
            full=factor/(1-u); trunc=factor*sum(u**a for a in range(n))
            assert full-trunc==full*u**n
            assert full < 20*q and full*q*S.sqrt(theta) < 32*q**2
            cnt['deep_tail']+=1
print('PASS',dict(cnt))
