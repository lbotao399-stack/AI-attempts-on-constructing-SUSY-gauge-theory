"""Independent rational check of raw signed derivative, including a Pf zero.
A finite algebra fixture, not a Wilson law or a test of the large-volume bound.
"""
from fractions import Fraction as Q
from itertools import combinations
import sympy as S

u,v=S.symbols('u v')
def pf(a):
    if not a.rows:return S.Integer(1)
    return sum((-1)**(j+1)*a[0,j]*pf(a.minor_submatrix(0,0).minor_submatrix(j-1,j-1)) for j in range(1,a.rows))
def skew(x):
    a=S.zeros(4)
    for (i,j),q in zip(combinations(range(4),2),x):
        a[i,j],a[j,i]=q,-q
    return a
# Every history has its own skew source tangents; one has rank two and zero Pf.
hist=[(1,[2,1,1,0,-1,2],[0,2,0,1,1,-2],[1,-3,2,0,1,3],2,-1),
      (2,[1,0,0,0,0,-1],[4,-1,1,-2,1,1],[2,0,3,-2,2,1],-3,5),
      (3,[1,0,0,0,0,0],[1,-2,3,2,1,2],[3,1,-2,3,1,-1],-1,-2)]
Z=Zu=Zv=Zuv=0; nonzero_sources_at_zero=False
for w,A,I,J,b,c in hist:
    A,I,J=map(skew,(A,I,J))
    p=pf(A+u*I+v*J).expand()
    p0=p.subs({u:0,v:0})
    pu=p.coeff(u,1).subs(v,0);pv=p.coeff(v,1).subs(u,0)
    puv=p.coeff(u,1).coeff(v,1)
    if p0:
        G=A.inv()
        f_i=(G*I).trace()/2;f_j=(G*J).trace()/2
        assert (pu,pv)==(p0*f_i,p0*f_j)
        assert puv==p0*(f_i*f_j-(G*I*G*J).trace()/2)
    else:
        assert puv and pu and pv;nonzero_sources_at_zero=True
    raw_uv=puv+b*pv+c*pu+b*c*p0
    Z+=w*p0;Zu+=w*(pu+b*p0);Zv+=w*(pv+c*p0);Zuv+=w*raw_uv
    # Independent symmetric four-point polarization of the fully reweighted
    # source through (1,1): polynomial coefficient, no log/sign at a Pf zero.
    assert S.expand(w*(1+b*u)*(1+c*v)*p).coeff(u,1).coeff(v,1)==w*raw_uv
assert Z>0 and nonzero_sources_at_zero
print('PASS: signed rational 4x4 raw Pf affine jets (positive, negative, zero histories); Z =',Z,'; mixed log Hessian =',S.factor((Zuv*Z-Zu*Zv)/Z**2))
# Local EOM independent proof against an arbitrary nondiagonal source on all
# histories, including zero: Pf(Q^T(A+sJ)Q)=det(Q)Pf(A+sJ), Q=I+tP/2.
P=S.diag(1,1,0,0);identity=S.eye(4)
for _,A,I,J,_,_ in hist:
    A,J=skew(A),skew(J);K=(P*A+A*P)/2;contact=(P*J+J*P)/2
    flat=pf(A+u*K+v*J).expand()
    raw_k,raw_j,raw_kj=flat.coeff(u,1).subs(v,0),flat.coeff(v,1).subs(u,0),flat.coeff(u,1).coeff(v,1)
    raw_contact=pf(A+u*contact).expand().coeff(u,1)
    assert raw_k==P.trace()*pf(A)/2 and raw_kj+raw_contact==P.trace()*raw_j/2
    Qmat=identity+u*P/2
    assert (pf(Qmat.T*(A+v*J)*Qmat)-Qmat.det()*pf(A+v*J)).expand()==0
print('PASS: raw source-dependent local EOM and cross contact, including the zero history.')
