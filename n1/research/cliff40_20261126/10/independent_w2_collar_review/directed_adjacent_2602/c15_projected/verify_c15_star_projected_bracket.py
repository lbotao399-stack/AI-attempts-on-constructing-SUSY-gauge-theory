from fractions import Fraction as F
r=F(1,6); s=F(1,16)
B=F(9,5)**28*94**4/48**9
assert r<=F(1,4) and s<F(1,4)
assert 216*r*r==6 and 48+96*s+120*s*s<55
p=(r**3/9)**7*(1-F(4,5)*r)**28/(3**6*B)
comp=(s**3/9)**7*(1-4*s)**28*F(90983,100000)/(3**55*B)
assert p>F(1,2**92) and comp>F(1,2**205)
print('PASS improved full weighted same-exterior enclosure 2^-92 < p < 1-2^-205')
