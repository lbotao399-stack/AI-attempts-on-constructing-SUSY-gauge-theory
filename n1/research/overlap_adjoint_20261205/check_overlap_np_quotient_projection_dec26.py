"""Finite algebra of quotient projection with subpower-amplified compensated null rows.
No interacting bound or physical matching certified.
"""
from fractions import Fraction as F
from itertools import product
import sympy as s
checks=0
for M in (2,3,5,9,16,31):
    # Model exponents: a=M^-100, null correlations a^(1/20)=M^-5,
    # U growth a^(-1/50)=M², exponent 1/20-2/50 positive.
    eps=F(1,M**5)
    G=s.Matrix([[3,1,eps,-eps],[1,4,2*eps,3*eps],[eps,2*eps,eps,0],[-eps,3*eps,0,2*eps]])
    # old full coordinate map with growing null block and same reference physical complement.
    for j,k in product(range(-2,3),repeat=2):
        U=s.Matrix([[1,1,0,0],[0,1,0,0],[M*M,j*M,j+3,k],[k*M,M*M,1,2]])
        if U.det()==0: continue
        P=s.diag(1,1,0,0)
        V=U[:,:2]
        residual=V.T*G*V-(P*V).T*G*(P*V)
        assert max(abs(z) for z in residual)<=F(100,M)
        assert (P*V).T*G*(P*V)==s.Matrix([[3,4],[4,9]])
        checks+=1
print("PASS",checks,"finite amplified-null congruences with exponent margin")
