from fractions import Fraction as F
from math import factorial

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)]
            for row in a]

I=[[1,0,0],[0,1,0],[0,0,1]]
Q=[[1,0,0],[0,-1,0],[0,0,-1]]
assert mm(Q,Q)==I
assert F(sum(I[i][i] for i in range(3)),3)==1
assert F(sum(Q[i][i] for i in range(3)),3)==-F(1,3)
# Coefficientwise proof of the I_{n-1}-I_{n+1}=2nI_n/x recurrence
# in variable x=η/2. Each x^(n-1+2j) has exact rational coefficient.
for n in range(1,8):
    for j in range(20):
        c=F(1,factorial(j)*factorial(j+n-1))
        if j:
            c-=F(1,factorial(j-1)*factorial(j+n))
        assert c==F(n,factorial(j)*factorial(j+n))
# Relative series coefficients, independently of κ/η.
for j in range(50):
    ratio=F(factorial(j+1),factorial(j+3))
    assert 0<ratio<=F(1,6)
print('exact adjoint normalized trace controls: +1, -1/3')
print('exact coefficientwise Bessel recurrence / bound controls: passed')
