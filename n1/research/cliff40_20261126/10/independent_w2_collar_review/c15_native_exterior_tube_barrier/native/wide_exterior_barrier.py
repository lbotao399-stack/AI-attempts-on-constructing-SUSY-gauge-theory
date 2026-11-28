from fractions import Fraction as F
from itertools import product
from math import prod

# canonical fine physical intercell links and union of two certified active rosters
E={(x,a) for x in product(range(6),repeat=4) for a in range(4) if x[a]%3==1}
old={((0,1,0,0),1),((3,4,3,3),1),((3,4,2,3),1),((3,4,4,3),1),((3,3,4,5),2),((3,3,1,1),2),((0,3,1,3),2),((5,3,1,3),2),((0,3,1,4),2)}
star={((3,3,3,4),3),((3,3,2,4),3),((3,3,4,4),3)}
assert len(E)==1728 and old|star <= E and len(E-(old|star))==1716
assert 48+F(8,1)/F(4726,10000)<65
# exp(.65)<2 since ln2=2*atanh(1/3)>2/3>.65.
assert F(65,100)<F(2,3)
# Integral_0^.2 exp(-65t) sin^2(t) dt;
# sin(t)>=t(1-1/150), exp(-13)<2^-13.
jlo=F(149,150)**2*F(2,65**3)*(1-F(197,2*2**13))
assert jlo>F(1,150000)
cap_hi=F(2,3*100**3)/jlo
assert cap_hi<F(1,10)
n=1700;r=F(1,100);R=12;t=4
k=n-(R//r)
assert k==500
transfer=2**8
mass=transfer*(1+F(1,10)*(t-1))**n/t**k
assert mass<F(1,10**104)
conditional=mass/(1-mass)
assert conditional<F(1,10**104)
assert 10**103*conditional<F(1,2)
print("physical_intercell=1728; common_spectators=1716; used=1700")
print("conditional_cap_upper=%.12g; measured_ball_upper=%.12g" %(float(cap_hi),float(mass)))
print("same-law complement given C > 1-1e-104; 1e103 predetermined centers still cover <1/2")

