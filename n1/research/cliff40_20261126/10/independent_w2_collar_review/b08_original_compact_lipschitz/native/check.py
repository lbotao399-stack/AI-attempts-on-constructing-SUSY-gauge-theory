from fractions import Fraction as F
m=F(1,2592); k=1/(2*(4+m)); V=36**3
assert 2*k/(1-6*k) <= 1 and (1+6*k)/(2*k) < 8
assert (2*k)*(12*k)/(1-6*k)**2<=6
assert 16*8==128 and 2*6*8*4+16*6==480
assert 3*24*2*128==18432 and 3*24*(8*128+2*480)==142848
assert 2**2*3*V<=750**2 and 8**2*3*V<=3000**2
assert 3*V==139968
print('PASS exact N36 full CAR and source derivative constants')
