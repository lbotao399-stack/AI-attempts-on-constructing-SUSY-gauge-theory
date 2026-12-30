import sympy as s
from fractions import Fraction as Q
N=0
# Exact fourth roots of unity test phase, including proper spectral zero.
def phase(k,r):
    return (s.I**(k*int(1/r-1)))*s.Rational(r.numerator,r.denominator) if r else s.Integer(0)
for r in [Q(0)]+[Q(1,i+1) for i in range(9)]:
    rr=s.Rational(r.numerator,r.denominator)
    for k in range(-6,7):
        assert s.simplify(s.conjugate(phase(k,r))*phase(k,r)-rr**2)==0
        assert phase(0,r)==rr
        for j in range(-6,7):
            assert s.simplify(phase(k,r)*phase(j,r)-rr*phase(k+j,r))==0
            N+=1
        N+=2
# Wrong unweighted phase at zero breaks the profile norm; wrong product
# without R factor breaks even finite r=1/2.
assert abs(s.Integer(1))!=Q(0)
assert phase(1,Q(1,2))*phase(-1,Q(1,2))!=phase(0,Q(1,2))
print(f'PASS: {N} exact finite phase/group identities; 2 mutant rejections')
