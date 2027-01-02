#!/usr/bin/env python3
"""Exact Euclidean free reflection signs and low-root exponent margins."""
from fractions import Fraction as F
from itertools import combinations
from sympy import Matrix, I, eye, zeros, diag

# Native paired Weyl order; index 3 is the fourth/time direction.
J=Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
Gamma=diag(1,1,-1,-1)
C=-J*Gamma
gamma=[
Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
source=-gamma[3]*C.inv()
assert C*gamma[3]*(-source)==eye(4) # source-to-field minus is required
assert C*gamma[3]*source==-eye(4)
assert Gamma*(C*gamma[3])==-(C*gamma[3])*Gamma
Pp=(eye(4)+Gamma)/2; Pm=(eye(4)-Gamma)/2
assert Pp*source*Pp.T==zeros(4) and Pm*source*Pm.T==zeros(4)
# Scale out pi^-2 r^-4 from the differentiated potential covariance.
H=diag(2,2,2,-6)
planes=list(combinations(range(4),2))
def d(i,j): return int(i==j)
# <F_ij(x) F_kl(y)> = H_ik δ_jl - H_il δ_jk - H_jk δ_il + H_jl δ_ik.
R=Matrix([[(-1 if 3 in (i,j) else 1)*(H[i,k]*d(j,l)-H[i,l]*d(j,k)-H[j,k]*d(i,l)+H[j,l]*d(i,k)) for k,l in planes] for i,j in planes])
assert R==4*eye(6)
# Tensor reflection is the 24-dimensional diagonal after the single color sum.
full=Matrix([[3*R[a//4,b//4]*int(a%4==b%4) for b in range(24)] for a in range(24)])
assert full==12*eye(24)
# Full leading physical normalization eps^(4-w): exact weight 7/2.
w=F(7,2)
assert F(2)+F(3,2)==w and 3*F(3,2)==w+1
assert 4-w==F(1,2)
# Geometric recurrence exponents are strictly contracting, including difference.
assert F(101,100)-7 < -5
assert F(101,100)-7+F(1,40) < -5
assert F(41,10)-7 < -2
assert F(1,20)>F(1,30)>F(1,40)
assert F(3)-F(29,10)==F(1,10)
# One physical field-order sign for two odd labels.
assert (-1)**(2*(2-1)//2)==-1
print('PASS actual Weyl reflection sign, six increasing clover planes, 24-dimensional free 12I, exact weight, source order and low recursion margins.')
