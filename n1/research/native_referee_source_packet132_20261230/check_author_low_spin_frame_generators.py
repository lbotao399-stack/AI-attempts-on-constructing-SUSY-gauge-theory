#!/usr/bin/env python3
import sympy as s
I=s.I
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
sig=pauli+[s.eye(2)]
met=[-1,-1,-1,1]
gam=[s.kronecker_product(pauli[1],p) for p in pauli]+[s.kronecker_product(pauli[0],s.eye(2))]
g5=gam[0]*gam[1]*gam[2]*gam[3]
T=-g5*gam[3]
C=s.diag(s.Matrix([[0,1],[-1,0]]),s.Matrix([[0,-1],[1,0]]))
S=C*gam[3]
simp=lambda m:m.applyfunc(s.simplify)
def lor(A):
    return simp(s.Matrix(4,4,lambda mu,nu:s.Rational(1,2)*met[mu]*met[nu]*s.trace(sig[mu]*A*sig[nu]*A.H)))
# Pure rotation A about axis 3, theta=pi/2.
A=(s.eye(2)-I*pauli[2])/s.sqrt(2)
L=lor(A)
assert L==s.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]])
R=(s.eye(4)-gam[0]*gam[1])/s.sqrt(2)
assert simp(R)==s.diag(A,A)
assert simp(T*R*T.inv())==R
# Boost A=e^(beta sigma3/2), beta=2 log2. Coordinates t'=c t-s x3.
A=s.diag(2,s.Rational(1,2))
L=lor(A); c=s.Rational(17,8); h=s.Rational(15,8)
assert L==s.Matrix([[1,0,0,0],[0,1,0,0],[0,0,c,-h],[0,0,-h,c]])
Snew=s.diag(2,s.Rational(1,2),s.Rational(1,2),2)
Sold=Snew.inv()
assert Snew==s.diag(A,A.H.inv())
assert T*Sold*T.inv()==Snew
# Canonical Euclid S,T two current covariants, independent per chiral output.
planes=[(i,j) for i in range(4) for j in range(i+1,4)]
for a0 in [0,2]:
    sv=[]; tv=[]
    for mu in range(4):
        for p,q in planes:
            cs=gam[p]*gam[q]*gam[mu]
            ct=(gam[q] if mu==p else -gam[p] if mu==q else s.zeros(4))
            for a in range(a0,a0+2):
                for b in range(4):
                    sv.append(cs[a,b]); tv.append(ct[a,b])
    assert s.Matrix.hstack(s.Matrix(sv),s.Matrix(tv)).rank()==2
# Reflection spin conjugation uses same coefficient for both S,T.
for mu in range(4):
    e=-1 if mu==3 else 1
    assert simp(gam[mu].conjugate()*S-e*S*gam[mu])==s.zeros(4)
print('PASS exact target Lorentz/spin block rotation and boost, cross-frame T, current rank2 each chirality and common reflection signs')
