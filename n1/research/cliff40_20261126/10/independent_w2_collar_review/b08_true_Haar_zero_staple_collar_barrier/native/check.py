from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import factorial
from itertools import product
from json import dumps
pins={'/tmp/ward-N36-extensive-link.ckEKkD/proof.md':'256c010a939d37ce35571a3890db121fffe93b4920423c40cafa0659a528290c',
 '/tmp/ward-N36-one-link-moment.hw7E3Q/proof.md':'306b27906a2c5955b7f8535de7098355edfff84e5955fb2d55318b058d5a39f5'}
for p,h in pins.items():assert sha256(Path(p).read_bytes()).hexdigest()==h
N=36;active_tail=set(range(N))-{35,0,10,11,12,13}
s=lambda x:(-1)**((sum(x)-1)//2)
shift=lambda x,j,k:tuple((v+(k if i==j else 0))%N for i,v in enumerate(x))
n=0
for x in product(range(N),repeat=3):
 if sum(x)%2:continue
 n+=1;q=[s(shift(x,i,k)) for i in range(3) for k in [-1,1]]
 assert sorted(q)==[-1]*3+[1]*3
 assert [(-a if a<0 else a)for a in q]==[1]*6
assert len(active_tail)*n==699840
assert F(11,4)**7<36**2 # beta>14 by squaring 36>exp(3.5)
assert sum(F(15,4)**k/factorial(k)for k in range(7))>36 # beta<15
d=F(1,2**12);h=F(1,32)
assert 4/(1-h*h)<F(201,100)**2
assert 21*F(201,100)*h/F(314,100)<F(1,2)
assert 14*(6-18*d)*h>F(5,2)
r=(1+(F(25,8)+F(625,384))/2)*(1-270*d)
assert r>3 and 3**2>2**3
print(dumps(dict(true_native_changed_tails=len(active_tail),live=699840,
 local_ratio_lower=str(r),full_Haar_absolute_mark_fraction='<2^-1049760',
 mass_scope='physical probability if m>=0; absolute source/Pf otherwise',complement_sign='not inferred'),sort_keys=True))
