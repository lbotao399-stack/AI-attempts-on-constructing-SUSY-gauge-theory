from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse,json
ap=argparse.ArgumentParser()
ap.add_argument('bad_event',type=Path); ap.add_argument('m0',type=Path)
a=ap.parse_args()
def load(p,hash):
 d=p.read_bytes();assert sha256(d).hexdigest()==hash;return json.loads(d)
b=load(a.bad_event,'404b17ecb009c4f580b11c0fad53b98099077000169384537e2fe58a402e1bd5')
m0=load(a.m0,'b508fb47bb716a7899f6e1bd813340f331aa9df9adb68516424b5989041ef7e8')
eta=F(1,41472);rho=F(1,10**7)
assert F(b['mass_abs_cap'])==eta and F(b['rho'])==rho
assert b['verified_Haar_enlarged_bad_upper']=='10^-14770'
assert b['negative_vacuum_over_Pplus_upper']=='10^-494'
assert m0['G1_original_strict_1e_neg']==123
C=8*(1+eta/rho)+eta**2/rho
assert C<2000
p=7776;f2=2592
assert f2**2*(F(p,p-1)*((4+eta)**2+4))**(p-1)<10**(2*5063)
assert ((4+eta)**2+4)**(p//2)<10**5059
bad_vac=F(2,10**(14770-5059-9224))
bad_mark=F(2,10**(14770-5063-9224))
r=F(1,8*819)
E=(r*r*F(1,2)*F(1,10**42)-f2*bad_vac)/F(216*2000)-bad_mark/216
D=F((648*16*4)**2,216)*(34**6+F(4,3)*35**6*F(2,10**8))
assert E>F(2,10**56) and D<2*10**16
assert E*E/D>F(1,10**128)
assert F(1,10**384)/(9216**2)>F(1,10**392)
print(json.dumps(dict(native_signed_mass_interval=['-1/41472','0'],good_accD_constant_upper=2000,good_accD_exact_display=float(C),E_coincident_lower=float(E),D_reverse_upper=float(D),G1_strict_10_neg=128,G3_strict_10_neg=392)))
