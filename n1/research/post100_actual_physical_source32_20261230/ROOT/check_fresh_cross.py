"""Exact finite noncommuting fresh-guard contact checks."""
from itertools import product
import sympy as S
n=0
for x,y,k in product(range(-1,2),range(-1,2),[S.Rational(1,3),S.Rational(2,3),S.Integer(1)]):
    M=S.Matrix([[S.Rational(1,2),S.Rational(1,9)],[S.Rational(1,9),S.Rational(2,3)]])
    X=S.Matrix([[1,x],[x,x*x+1]])
    L=(M.inv()+X).inv()
    T=S.Matrix([[S.Rational(1,3),S.Rational(x,4)],[S.Rational(y,5),S.Rational(1,2)]])
    W=S.Matrix([[1,y],[y,y*y]])  # singular positive guard
    I=S.eye(2); A=T*(I-M); B=I+k*T*(I-M)*T.T
    F=M+W; G=F+k*A.T*B.inv()*A
    Lp=(I+k*T*(L.inv()-I)*T.T).inv()
    Mp=(B+k*A*F.inv()*A.T).inv()
    J=G.inv()*A.T*B.inv()
    Z=(L.inv()-M.inv())*M
    Zp=(Lp.inv()-Mp.inv())*Mp
    assert J==F.inv()*A.T*Mp
    assert Zp==k*T*Z*(T.T*Mp+J)+k*T*(L.inv()-I)*W*J
    # No-new-guard old relative trace cannot increase (same actual row and contact).
    M0p=(I+k*T*(M.inv()-I)*T.T).inv()
    assert S.trace((Lp.inv()-M0p.inv())*M0p)<=S.trace(Z)
    n+=1
print(f"PASS: {n} exact noncommuting singular fresh-guard cross identities and old relative trace contractions.")
