from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import comb
p=Path(__file__).resolve().parent/'verify_c15_forest_560_spatial.py'
s=p.read_bytes();assert sha256(s).hexdigest()==(p.parent/'main_sha.txt').read_text().strip()
en={'__file__':str(p)};exec(compile(s,str(p),'exec'),en)
D,es=en['D'],en['es']
a=F(191,100)
N=F(2592,1295)
assert D['cost'][2]<=180000 and D['row']<=180000
assert F(1,10)+2*F(180,1000)*(1+2*N)<a
sqlo,sqhi=F(6928,1000),F(6929,1000)
assert sqlo*sqlo<48<sqhi*sqhi
assert 1-F(1,288)>F(99,100)
p=F(25,1000)+3*F(1,10**8)
assert 1/(1-(p/2)**2)<F(101,100)**2
q=es(F(1,2)+a/sqlo)[1]*(F(101,100)*p*sqhi/F(99,100))**3
ratio=F(1006,1000)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2
assert ratio<F(104,100)
failure=ratio*comb(560,29)*q**29
print('true full native physical conditional cap and failure',float(q),float(failure),flush=True)
assert failure<F(6,10**8)
print('PASS actual whole lifted law >99.999994% with >=532 original marked chords>.025 and >=422 shared faces')
