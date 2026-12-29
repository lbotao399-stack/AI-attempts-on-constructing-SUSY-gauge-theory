#!/usr/bin/env python3
"""Exact rational retained charge/Pf polynomial/weighted mixed-row variance checks."""
import sympy as s
from itertools import combinations
from functools import lru_cache
x=s.symbols('x'); J=s.Matrix([[0,1],[-1,0]]);I2=s.eye(2);I4=s.eye(4)
Q=s.zeros(4);Q[:2,2:]=I2;Q[2:,:2]=-I2
G4=s.diag(1,1,-1,-1); Js4=s.diag(J,-J)
@lru_cache(None)
def pf_tuple(A):
    if not A:return s.Integer(1)
    return s.expand(sum((-1)**(j+1)*A[0][j]*pf_tuple(tuple(tuple(A[a][b] for b in range(len(A)) if b not in (0,j)) for a in range(len(A)) if a not in (0,j))) for j in range(1,len(A))))
def pf(A):return pf_tuple(tuple(tuple(row) for row in A.tolist()))
def positive_root_check(F):
    P=s.Poly(F,x); valuation=min(mon[0] for mon,c in P.terms() if c)
    P=s.Poly(s.cancel(P.as_expr()/x**valuation),x)
    if P.degree()==0:return 0,valuation
    roots=0
    for p,mult in P.sqf_list()[1]:
        assert p.eval(0)!=0
        assert p.count_roots(-s.oo,0)==p.degree(),p
        roots+=mult*p.degree()
    assert roots==P.degree()
    return roots,valuation
checks=0; neg_shifts=0; zero_roots=0
for m in map(s.Rational,['1/17','1/5','1/2']):
  cases=[(['1/3','2/7','1'],[[1,s.Rational(1,2),0],[s.Rational(1,3),1,s.Rational(1,4)]],None),
         (['0','1/4','unit'],[[s.Rational(1,3),s.Rational(2,3),1]],None),
         (['unit','unit'],[[1,1]],None),
         (['1/5','3/7'],[[1,s.Rational(1,2)]],[0,1]),
         (['1/5','3/7'],[[1,s.Rational(1,2)]],[2,3]),
         (['1/5','unit'],[[1,0],[0,0]],None)]
  for ts,coeff,rows in cases:
    K=s.diag(*[(s.zeros(4) if t=='unit' else (m*I4-s.Rational(t)*Q)/(m*m+s.Rational(t)**2)) for t in ts])
    B=s.kronecker_product(s.Matrix(coeff)/4,I4)
    Js=s.diag(*([Js4]*len(coeff))); Gs=s.diag(*([G4]*len(coeff)))
    if rows is not None:
        B=B[rows,:];Js=Js.extract(rows,rows);Gs=Gs.extract(rows,rows)
    H=B*K*B.T; M=H*Js
    assert M.T==-M and H.T==Gs*H*Gs
    d=B.rows;r=d//2
    sig=[int(Gs[2*i,2*i]) for i in range(r)];rm=sig.count(-1)
    coeffs={};Fo=0; Fsum=0; F1=0; F2=0
    for k in range(r+1):
      for T in combinations(range(r),k):
        I=[i for l in T for i in [2*l,2*l+1]]
        a=s.prod(sig[l] for l in T)*pf(M.extract(I,I));l=sum(sig[i] for i in T)
        assert a>=0
        coeffs[l]=coeffs.get(l,0)+a; Fsum+=a; F1+=l*a; F2+=l*l*a
        if k%2:Fo+=a
        checks+=1
    assert Fsum>=1
    F=s.expand(sum(a*x**l for l,a in coeffs.items()))
    lhs=s.cancel(F**2);rhs=s.cancel((s.eye(d)+H*s.diag(*[x**int(Gs[i,i]) for i in range(d)])).det())
    assert s.cancel(lhs-rhs)==0
    roots,monomial=positive_root_check(s.expand(x**rm*F));zero_roots+=monomial>0;neg_shifts+=monomial-rm<0
    assert roots<=r
    variance=F2/Fsum-(F1/Fsum)**2
    assert variance>=0 and variance<=r*(Fo/Fsum)*(1-Fo/Fsum)
    P=B.T*B;KA=(s.eye(K.rows)+K*P).inv()*K
    assert KA+KA.T==2*KA*(m*s.eye(K.rows)+P)*KA.T
    sq=(B*KA*(B*KA).T).trace()
    assert variance==m*sq/2
    assert m*Fsum*sq<=2*r*Fo
    checks+=9
assert zero_roots>0 and neg_shifts>0
print(f'{checks} exact rational Laurent/Pf, negative-root Sturm, signed parity shift, variance and profile mixed-row checks passed; shifted={neg_shifts}, zero-root={zero_roots}')
