from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import comb
p=Path(__file__).resolve().parent/'verify_c15_forest_506_spatial.py'
s=p.read_bytes();assert sha256(s).hexdigest()==(p.parent/'main_sha.txt').read_text().strip()
en={'__file__':str(p)};exec(compile(s,str(p),'exec'),en)
D,es=en['D'],en['es']
combined=[F(x,10**6) for x in D['cost']]
ds=F(126,1000)
assert combined[0]<F(139,1000) and combined[1]<F(142,1000)
assert combined[2]<F(159,1000) and combined[3]<F(6827,100)
h0,h1,hS,hm=F(139,1000)/ds,F(142,1000)/ds,F(6827,100)/ds,F(159,1000)/ds
b=F(374,10)
assert 40-2*hm>b
root=F(78,1000);lm=F(114,1000)
assert F(3)/(16+4*8*b/(b+8)*(1-F(3)/(2*(b-8)))-2*hm)<root
assert F(3)/(b-8)+F(128)/(b-8)**2*root<lm
assert F(3)/(48-2*hm)<lm
assert lm*es(F(5,10)*lm)[1]*F(1005,1000)*(1+F(7,10**5)/F(348,1000))/(1-(F(7,10**5)+F(1,10**30))/F(348,1000))<F(124,1000)
L=F(0)
for r,l,p in ((F(140,1000),F(187,1000),F(345,1000)),(F(124,1000),F(151,1000),F(429,1000))):
 r=F(1006,1000)*r+F(1,1000);l=F(1006,1000)*l+F(1,1000)
 L+=p/es(F(138,1000)+(F(1,10)+h0)*r+6*(F(1,10)+h1)*l+F(124,1000)*hS)[1]*F(1265,1000)/F(1001,1000)
sup=es(h0+6*h1+F(124,1000)*hS)[1]*F(115,100)*F(1278,1000)*F(1001,1000)*F(1005,1000)
p=F(25,1000)+3*F(1,10**8)
assert 1/(1-(p/2)**2)<F(101,100)**2
assert 48+2*hm<51 and F(7142,1000)**2>51
q=es(F(9,10))[1]*(F(101,100)*p*F(7142,1000)/F(99,100))**3
failure=comb(506,95)*q**95*sup/L
print('physical small-mark failure upper',float(failure),flush=True)
assert failure<F(1,10**6)
print('PASS original physical support >99.9999% on >=412 face chords>.025 including >=92 genuinely shared')
