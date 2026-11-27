from itertools import product
from fractions import Fraction as F
S=list(product(range(6),repeat=3)); E={x for x in S if sum(x)%2==0}; O=set(S)-E
step=lambda x,i,d=1:tuple((v+(d if k==i else 0))%6 for k,v in enumerate(x))
assert len(S)==216 and len(E)==len(O)==108
assert {step(x,0) for x in O}==E
for x in S:
 n={step(x,i,d) for i,d in product(range(3),(-1,1))}
 assert len(n)==6 and x not in n
assert F(1,2*12**2)-F(1,24*12**4)>F(1,289)
assert F(1,289)/(7+2*F(1,289))==F(1,2025)
assert F(1,2025)-F(1,2592)>0
assert 1-F(216,3**7)>F(90,100)
t0,t1=F(314,100*18),F(22,7*18)
assert t0*t0/2-t1**4/24>F(3,200)
assert F(3,200)/(2+2*F(3,200))==F(3,406)
assert F(3,406)-F(1,150)>F(1,1500)
print("PASS actual native checkerboard/matching, seven-column exclusion and exact signed-mass allowances")

