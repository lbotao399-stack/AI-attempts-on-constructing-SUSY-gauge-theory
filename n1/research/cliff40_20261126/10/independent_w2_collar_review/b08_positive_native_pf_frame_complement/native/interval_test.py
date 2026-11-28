from fractions import Fraction as F
from itertools import combinations_with_replacement, combinations
from collections import Counter
from math import factorial,prod
from decimal import Decimal
from ising_interval import Directed
N=36;V=N**4;m=F(1,5184)
D=Directed();pt=D.point
Plo=F(314159265358979323846,10**20); Phi=Plo+F(1,10**20)
# cos monotone on [0,pi], alternating upper of Taylor through degree 24;
# rational outward rounding bounds common denominator.
cos=[]
for j in range(19):
 if j==18:cos.append(F(-1));continue
 x=2*Plo*j/N
 y=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(13))
 u=1<<52;cos.append(min(F(1),F(-(-y.numerator*u//y.denominator),u)))
a=1<<52;s=0;nn=0
for ii in combinations_with_replacement(range(19),4):
 mult=24//prod(factorial(n) for n in Counter(ii).values()) *prod(1 if i in (0,18) else 2 for i in ii)
 c=[cos[i] for i in ii];den=m+4-sum(c)
 assert den>0
 z=mult*sum((1+c[i])*(1+c[j]) for i,j in combinations(range(4),2))/(6*den*V)
 s+=-(-a*z.numerator//z.denominator);nn+=mult
g=F(s,a)
assert nn==V and g<F(3,5)
r=F(3341,25000)
cp=(1-r*r)/(1+r*r);sp=2*r/(1+r*r)
assert sp<F(263,1000)
# Pf ratio using mean singular value of the 48 x 48 cavity perturbation.
# ||Delta||_F/sqrt(48) = (2 sin phi)*sqrt(2/3)
assert F(817,1000)**2>F(2,3)
x=g*2*sp*F(817,1000)
assert (1+x)**24<2**7
pure=F(355,10**11)
p=pure/(2**7) # conservative comparison; sharper ratio useful below
p2=pure/(1+x)**24
assert 46656*p-46656*46655*p*p/2>F(1,10**6)
print(dict(m=str(m),physical_native_cavity_g_upper=float(g),pf_pair_ratio_factor_upper=float((1+x)**24),
 minimum_physical_block_defect=float(p2),whole_actual_signed_physical_G_fail_floor='1e-6',native_mode_multiplicity=nn))
assert (1+x)**24<80
p=pure/80
assert 46656*p-46656*46655*p*p/2>F(207,10**8)
print('positive half-cap interval strictly > 2.07e-6')
