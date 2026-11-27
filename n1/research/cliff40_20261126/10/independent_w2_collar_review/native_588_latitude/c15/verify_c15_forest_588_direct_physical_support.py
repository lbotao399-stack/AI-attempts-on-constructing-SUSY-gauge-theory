from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import comb
p=Path(__file__).resolve().parent/'verify_c15_forest_588_native_q.py'
s=p.read_bytes();assert sha256(s).hexdigest()==(p.parent/'main_sha.txt').read_text().strip()
en={'__file__':str(p)};exec(compile(s,str(p),'exec'),en)
D,exp_int,up,Q,H,ratio=(en[k] for k in ('D','exp_int','up','Q','H','ratio'))
a=F(191,100)
assert D['cost'][2]<=180000 and D['row']<=180000
assert F(1,10)+2*F(180,1000)*H<a
sqlo,sqhi=F(6928,1000),F(6929,1000)
assert sqlo*sqlo<48<sqhi*sqhi
assert 1-F(1,288)>F(99,100)
p=F(25,1000)+3*F(1,10**8)
assert 1/(1-(p/2)**2)<F(101,100)**2
q=F(exp_int(up(F(1,2)+a/sqlo),True),Q)*(F(101,100)*p*sqhi/F(99,100))**3
failure=ratio*comb(588,30)*q**30
print('actual cap and failure',float(q),float(failure),flush=True)
assert failure<F(6,10**8)
print('PASS actual whole lifted law >99.999994% with >=559 original marked chords>.025 and >=481 shared')
