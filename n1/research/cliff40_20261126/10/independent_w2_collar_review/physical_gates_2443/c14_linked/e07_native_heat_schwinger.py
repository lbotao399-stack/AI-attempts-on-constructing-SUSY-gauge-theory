from fractions import Fraction as Q
from math import comb
p=lambda w:64*w*w+24*w-64
assert p(Q(1))==24 and p(Q(-1))==-24 and p(Q(3,5))==Q('-26.56')
q=[3584,-5048,-6720,5120,4096]
def bern(a,b):
 c=[sum(Q(q[k])*comb(k,j)*a**(k-j)*(b-a)**j for k in range(j,5))for j in range(5)]
 return [sum(c[j]*Q(comb(k,j),comb(4,j)) for j in range(k+1)) for k in range(5)]
top=max(z for i in range(200) for z in bern(Q(i-100,100),Q(i-99,100)))
assert top < 4390
assert 24*3*8**2*7/16**2==126
print('native beta8 Casimir one-cut polynomial point upper 24, noncentral w=3/5 value',p(Q(3,5)))
print('native beta8 second-Casimir Bernstein upper',float(top),'<4390')
print('first derivative heat-side CAR row leaf upper relative to original AP Z',126)
