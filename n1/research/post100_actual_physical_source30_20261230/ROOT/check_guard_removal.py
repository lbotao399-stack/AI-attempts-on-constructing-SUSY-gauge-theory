"""Exact finite guarded/unguarded Woodbury and cyclic trace checks."""
from itertools import product, combinations
import sympy as S
def psd(M):
    assert M==M.T
    return all(M.extract(i,i).det()>=0 for k in range(1,M.rows+1) for i in combinations(range(M.rows),k))
n=0
for x,y,t in product(range(-1,2),range(-1,2),[S.Rational(1,3),S.Rational(2,3),S.Integer(1)]):
    H=S.diag(S.Rational(1,2),S.Rational(1,3),S.Rational(1,4))
    P=S.diag(1,0,1)
    A=S.Matrix([[1,x,S.Rational(1,2)],[y,S.Rational(1,3),1]])
    G0=H+t*A.T*A; Gg=G0+P
    L=S.eye(2)-t*A*G0.inv()*A.T; Lg=S.eye(2)-t*A*Gg.inv()*A.T
    D=Lg-L
    assert psd(D) and psd(D-D*D)
    inds=[0,2]
    Q=Gg.inv().extract(inds,inds)
    assert (S.eye(2)-Q).inv()==S.eye(2)+G0.inv().extract(inds,inds)
    assert S.trace(L.inv()*D)==t*S.trace(A*H.inv()*P*Gg.inv()*A.T)
    for i in range(2):
        e=S.eye(2)[:,i]; w=P*Gg.inv()*A.T*e
        assert (e.T*D*e)[0]==t*((w.T*w)[0]+(w.T*G0.inv()*w)[0])
        assert (e.T*D*e)[0]<=2*t*(w.T*H.inv()*w)[0]
    n+=1
print(f"PASS: {n} exact positive guard removal, local diagonal and relative trace checks.")
