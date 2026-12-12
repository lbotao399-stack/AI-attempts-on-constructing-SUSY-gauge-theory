#!/usr/bin/env python3
"""Exact test of the actual AP/P constant noncommuting Wilson symbol."""
import sympy as s
I=s.I
z=s.zeros(2)
i2=s.eye(2)
P=(s.Matrix([[0,1],[1,0]]),
   s.Matrix([[0,-I],[I,0]]),
   s.Matrix([[1,0],[0,-1]]))
g=[z.row_join(-I*p).col_join((I*p).row_join(z)) for p in P]
g.append(z.row_join(i2).col_join(i2.row_join(z)))
g5=g[0]*g[1]*g[2]*g[3]
Lc=(s.Matrix([[0,0,0],[0,0,-1],[0,1,0]]),
    s.Matrix([[0,0,1],[0,0,0],[-1,0,0]]),
    s.Matrix([[0,-1,0],[1,0,0],[0,0,0]]))
kron=s.kronecker_product
i3=s.eye(3)
i4=s.eye(4)
c=s.Matrix([1,I,0])
N=3   # exact algebraic nontrivial AP phase pin; other N analytic in the note.
tt=s.pi/N
Rt=i3+s.sin(tt)*Lc[2]+(1-s.cos(tt))*Lc[2]**2
p=s.cos(tt)+I*s.sin(tt)
Ut=s.simplify(p*Rt)
assert s.simplify(Ut*c-c)==s.zeros(3,1)
assert s.simplify(Ut.H*c-c)==s.zeros(3,1)
passed=0
for t in [s.Rational(1,11),s.Rational(1,4),s.Rational(2,5),s.Rational(3,5)]:
    cs=(1-t*t)/(1+t*t)
    ss=2*t/(1+t*t)
    R=[i3+ss*L+(1-cs)*L**2 for L in Lc[:2]]
    R.extend([i3,Ut])
    for eps in (0,s.Rational(1,71),-s.Rational(1,71)):
        m=eps-1+cs
        assert -2<m<0
        D=m*s.eye(12)
        for gi,Ti in zip(g,R):
            D+=kron(i4,i3-(Ti+Ti.H)/2)+kron(gi,(Ti-Ti.H)/2)
        H=kron(g5,i3)*D
        assert s.simplify(H-H.H)==s.zeros(12)
        for j in (0,2):
            v=kron(i4[:,j],c)
            chir=g5[j,j]
            assert chir in (-1,1)
            assert s.simplify(D*v-eps*v)==s.zeros(12,1)
            assert s.simplify(H*v-eps*chir*v)==s.zeros(12,1)
            assert s.simplify((v.H*kron(g5,i3)*v)[0]/(v.H*v)[0])==chir
            passed+=1
print(f"{passed} exact original AP/P constant Wilson eigenvectors and mass tangents")
