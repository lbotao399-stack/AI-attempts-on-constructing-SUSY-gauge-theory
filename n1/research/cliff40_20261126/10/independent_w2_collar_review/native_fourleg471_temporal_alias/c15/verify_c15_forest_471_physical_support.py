from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import comb
p=Path(__file__).resolve().parent/'verify_c15_forest_471_spatial.py'
s=p.read_bytes();assert sha256(s).hexdigest()==(p.parent/'main_sha.txt').read_text().strip()
en={'__file__':str(p)};exec(compile(s,str(p),'exec'),en)
combined=en['combined'];es=en['es']
ds=F(194,1000)
assert combined[0]<F(135,1000) and max(combined[1:7])<F(140,1000)
assert max(combined[7:])<F(153,1000) and sum(combined[7:])<F(590,10)
h0,h1,hS,hm=F(135,1000)/ds,F(140,1000)/ds,F(590,10)/ds,F(153,1000)/ds
b=F(384,10)
assert 40-2*hm>b
root=F(78,1000);lm=F(111,1000)
assert F(3)/(16+4*8*b/(b+8)*(1-F(3)/(2*(b-8)))-2*hm)<root
assert F(3)/(b-8)+F(128)/(b-8)**2*root<lm
assert F(3)/(48-2*hm)<lm
assert lm*es(F(5,10)*lm)[1]*F(1005,1000)*(1+F(7,10**5)/F(348,1000))/(1-(F(7,10**5)+F(1,10**30))/F(348,1000))<F(121,1000)
L=F(0)
for r,l,p in ((F(140,1000),F(187,1000),F(345,1000)),(F(124,1000),F(151,1000),F(429,1000))):
 r=F(1006,1000)*r+F(1,1000);l=F(1006,1000)*l+F(1,1000)
 L+=p/es(F(138,1000)+(F(1,10)+h0)*r+6*(F(1,10)+h1)*l+F(121,1000)*hS)[1]*F(1265,1000)/F(1001,1000)
sup=es(h0+6*h1+F(121,1000)*hS)[1]*F(115,100)*F(1278,1000)*F(1001,1000)*F(1005,1000)
p=F(25,1000)+3*F(1,10**8)
assert 1/(1-(p/2)**2)<F(101,100)**2
assert 48+2*hm<50 and F(7072,1000)**2>50
q=es(F(9,10))[1]*(F(101,100)*p*F(7072,1000)/F(99,100))**3
assert comb(471,66)*q**66*sup/L<F(1,10**5)
print('PASS actual 471 support >99.999% with >=406 marked chords>.025, >=107 are genuinely coupled faces')
