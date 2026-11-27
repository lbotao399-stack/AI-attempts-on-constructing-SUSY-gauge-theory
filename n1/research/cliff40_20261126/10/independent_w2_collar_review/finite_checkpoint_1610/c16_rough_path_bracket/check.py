from fractions import Fraction as F
R=21
pairs=[(abs(x),abs(x-y),abs(y)) for x in range(-R,R+1) for y in range(-R,R+1)]
assert max(sum(ls) for ls in pairs)==84
assert max(sum((n+5)//6 for n in ls) for ls in pairs)<=17
for C in (F(1,10**6),F(1,100),F(672,1000),F(1),F(3),F(9)):
    rho=min(C/672,F(1,1000))
    amp=min(C/32,F(1,32))
    assert 4*rho<amp and 17*amp<C
assert (1-F(1,41472)-F(1,16)-F(1,16))**2>F(3,4)
print('PASS periodic defect-word visits, nonflat outside previous saturation, AP positive margin')
