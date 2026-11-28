from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import factorial
pins={'center_geometry.py':'9140d2079d277df43e4f6766c0d5e0d8e4fd2da0e1b8c55b805ed12c5cc8b787',
 'center.log':'774b5d5493a95ae33c5481ec184279d45db036a06b2ed49e66cae4a0de6ade42',
 'c15_native_nine_center_sector_union.md':'0e7e61844aa235ba05e23a2fdc17bc1bd40ca8bffc1f8e3a54aa911c48ee75b5'}
for p,h in pins.items():assert sha256(Path(p).read_bytes()).hexdigest()==h
ni,ne=2176,1719;n=ni+ne
r=Q('2e-9');ri,re=Q('.001'),Q('.04')
Z=((1+Q('.0039'))/(1-Q('.0039')))**2
assert r<ri<re and Q(2,1300)+ri<Q('.003')
# Compare each shifted collar against its own disjoint expanded rooted product.
# All exact sector and active-nine anchor integrals cancel when summed.
c=400*r+400*ni*ri+66*ne*re
expceil=-(-c.numerator//c.denominator)
vol=(2**n*r**(3*n)/factorial(3*n))/((Q('.99')**2/3)**n*ri**(3*ni)*re**(3*ne))
p=Z*3**expceil*vol
lo,hi=0,300000
while hi-lo>1:
 j=(lo+hi)//2
 if p<Q(1,10**j):lo=j
 else:hi=j
print('measured all-center union probability < 10^(-%d), comparison cost cap e^%d'%(lo,expceil))
assert p<Q(1,10**110000)
# Native accretive shifted Schur ball: U=Q L^-1 Q*, Re U>=U*U-|m|(GQ*)*(GQ*).
D=Q(1,4)+Q('1.456')**2/2592
P0=D/2
Pz=Z*P0
assert Pz<Q('.1275')
assert 4*Pz+4*D<Q('1.514')
assert (4*Pz+4*D)+Q('3.323e-6')/(1-p)<Q('1.515')
print('nonnegative same-law raw off-diagonal complement / positive Z upper',float(Pz))
print('raw complement connected sign transfer tolerance 1.515 times actual p; bound exponent',lo)
