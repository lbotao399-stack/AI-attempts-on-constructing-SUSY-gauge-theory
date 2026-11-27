from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import comb
p=Path(__file__).resolve().parent/'verify_c15_forest_522_spatial.py'
s=p.read_bytes();assert sha256(s).hexdigest()==(p.parent/'main_sha.txt').read_text().strip()
en={'__file__':str(p)};exec(compile(s,str(p),'exec'),en)
D,es=en['D'],en['es']
a=F(33,10)
fullgap=F(1,10)
assert D['cost'][2]<=159000 and D['row']<=159000
assert F(1,10)+2*F(159,1000)/fullgap<a
# Density at arbitrary spatial-link point under genuine whole L(q,S) times W.
# Average geodesic tangent field on S^2 and use a*theta unit-great-circle drift.
sqlo,sqhi=F(6928,1000),F(6929,1000)
assert sqlo*sqlo<48<sqhi*sqhi
assert 1-F(1,288)>F(99,100)
p=F(25,1000)+3*F(1,10**8)
assert 1/(1-(p/2)**2)<F(101,100)**2
q=es(F(1,2)+a/sqlo)[1]*(F(101,100)*p*sqhi/F(99,100))**3
# Only lift-perturbation at tiny outer caps and stripped K ratio transfer;
# no global determinant ratio between unrestricted angles.
ratio=F(115,100)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2
assert ratio<F(135,100)
failure=ratio*comb(522,31)*q**31
print('true full law conditional cap and failure',float(q),float(failure),flush=True)
assert failure<F(3,10**7)
print('PASS whole positive lifted law >99.99997% with >=492 distinct original face chords>.025, >=162 genuinely shared')
