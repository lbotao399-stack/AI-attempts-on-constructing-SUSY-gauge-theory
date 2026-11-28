from fractions import Fraction as F
V=36**3; L=3*V; N=36
assert L<2**18 and N-6==30 and 36//2-36//3==6
kappa=F(2592,2*(4*2592+1))
assert kappa>F(1,9)
assert 6+F(2,2592)<7 and (6+F(2,2592))**2-4>32
assert 4*1547934105600*4<2**45 # log36<4
assert 3*L*2**71 +5*L+2*(2**69+1)<2**92
assert 2*2**96+2*2**73+23<2**100 # degree log bound
assert 3*2**73+4<2**96
print('PASS exact native dimension, pole, collar and explicit degree exponent ledger')
