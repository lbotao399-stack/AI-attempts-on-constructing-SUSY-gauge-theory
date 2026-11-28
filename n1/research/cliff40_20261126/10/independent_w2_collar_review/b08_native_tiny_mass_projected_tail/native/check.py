from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from json import dumps
pins={
'/tmp/ward-N36-marked-orientation.XniCXQ/MARKED.md':'a300b8b75db2fb039d5bf31078f0542e9be5d36661eb51c9b82a8f940c4eb39c',
'/tmp/ward-N36-weighted-ball.t9sHhj/BALL.md':'09434d5d493ce7b0868d67bdd1f0a0cd1c8c21034dd3ec3fc10be8562cc329b9',
'/tmp/ward-N36-Hprime-normalized.kddPEQ/floor.md':'054157621c1d2f78a0440e8940bc70257f42878bad147e160387b894f2515afb',
'/tmp/ward-N36-cofactor-L2.ElTM9D/COFACTOR.md':'afa6e11019188f3f0acaa26be674f0dbe307404922c4748037c25335ddf20d21'}
for p,h in pins.items():assert sha256(Path(p).read_bytes()).hexdigest()==h
N=36;V=N**4;r=6*V;k=16384
assert 21<2**5 and 2*r<2**26 and 4*216*12**2<2**20
assert (4+F(1,2592))**2+4<21 and (1-F(1,2592))**6>F(1,2)
assert 576**4 < 2**40 and F(11,4)**3<2**5 and 15**6<2**24
E=11897+(k-27)*N**3//2;A=85*V+33
assert (E-A,E-2*A-2,E-2*A-3)==(238820600,96053205,96053204)
print(dumps(dict(N=N,V=V,k=k,one_amplitude_exponent=E-A,P_drop_exponent=E-2*A-2,
 P_orientation_exponent=E-2*A-3,Pf_threshold_exp=(k+1)*r,weighted_probability_exponent=E,
 matched_source_scale_upper_exp=A,scope='literal original ultra-small tail only'),sort_keys=True))
