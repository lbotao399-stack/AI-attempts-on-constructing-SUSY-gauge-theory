from fractions import Fraction as F
# A=0, no varying gauge, K=1; exact one-mode F=diag(b,a).
b,a=F(5,4),F(1,4)
I=b;J=1/b;hoptr=b**6+a**6
witness=I**4/J**2
assert witness==b**6
assert witness/hoptr==F(15625,15626)
# Same marked squared trace but exterior parity row may vanish.
b=a
assert b-a==0 and b>0
print('PASS exact quadratic witness saturates diagonal AP control; exterior cancellation still possible.')
