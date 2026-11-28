from fractions import Fraction as Q
N=36;V=N**4
assert Q(12*V*18*16,2**40)<Q(1,16)
assert Q(48*V*2**45,2**80)<Q(1,2)
E=Q(545*V+4,2**44*V)
mark=4*2592*216*48*E
assert mark<Q(1,256)
assert Q(1,48)-Q(16,2**45)>Q(1,64)
assert Q(4*216*48**2*64,2**90)<Q(1,2**63)
assert 4*Q(1,2**80)*Q(1,2**8)==Q(1,2**86)
assert 4*(Q(1,2**80)+Q(1,2**63))*Q(1,2**8)<Q(1,2**68)
assert 2*Q(1,2**80)*Q(1,2**63)==Q(1,2**142)
print(f'whole physical E A / V < {float(E):.16g}; all six absolute mark limits < {float(mark):.16g}')
print('signed endpoint chart-deletion uncertainties: critical <2^-86; critical + generic <2^-68; specified mixed chart product <2^-142')
