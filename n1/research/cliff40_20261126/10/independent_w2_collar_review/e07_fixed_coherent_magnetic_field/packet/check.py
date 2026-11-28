from fractions import Fraction as F
M=12;N=36
s=[(0,1,0,-1)[j%4] for j in range(M)]
d=[s[(j+1)%M]-s[j] for j in range(M)]
assert set(d)=={-1,1}
assert [d[(j-1)%M]-d[j] for j in range(M)]==[2*c for c in s]
assert F(6,5)**12/2>4
assert F(1,2)**12/8==F(1,2**15)
assert F(1,1024*N**3*2**17)>F(1,2**50)
assert F(2,36**2)-F(1,2592)>F(1,1024)
assert F(12*N**4*2**15,2**120)<F(1,16)
assert F(2**55,2**120)<F(1,2**51)
print('PASS fixed genuine coarse sine stripe and uniform AP/contact collar budgets')
