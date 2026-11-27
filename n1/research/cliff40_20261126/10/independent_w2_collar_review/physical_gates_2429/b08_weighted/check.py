from fractions import Fraction as F
n=36; beta=8
theta=F(1,10**17)
M=18**3*36; L=M//18
assert L==11664 and M==209952
assert 1-(4*theta)**2/2>F(1,2)
assert beta*L>40000*F(2303,1000)
for lam in [F(1),F(1,7),F(1,10**8)]:
    delta=theta*lam/100
    eta=delta/16
    assert theta-delta/4+eta<theta
    assert (12*(delta+4*eta)/theta)**3<lam/2
assert F(168,25)-F(1700000000000)*theta>6
print('PASS native shared-wall packing, radial wall suppression and same-law clipped c2 checks')
