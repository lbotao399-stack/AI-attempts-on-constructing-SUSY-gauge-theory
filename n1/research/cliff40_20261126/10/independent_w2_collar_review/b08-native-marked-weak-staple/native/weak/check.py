from fractions import Fraction as Q
V=36**4
E=Q(4,3)*12*1547934105600*Q(95,16)
lower=2173*8*V+40066
assert (Q(8,3))**3>16
assert 24*V<2**26 and 12*V*17<2**29
assert Q(3,4)**10>Q(1,32)
assert 5**80*2**(8*727)<2**6002
assert (2*2**26*25)**4<2**128
assert 6002+4*(45+29+8*727)+128<40000
assert E-90*V-67-lower>2**47
print(f"V={V}; E={E}; marked norm lower > 2^-{lower}")
print(f"weak / full original marked norm < 2^-{int(E-90*V-67-lower)} < 2^-{2**47}")
