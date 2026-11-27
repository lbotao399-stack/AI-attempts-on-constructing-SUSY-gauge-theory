from fractions import Fraction as F
from pathlib import Path
import hashlib,json,numpy as np,sys
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'ward_sample.py').read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
sys.path.insert(0,str(p))
from ward_sample import BIVECTOR
for k in range(4):
    rows=BIVECTOR[3:,k,:]
    assert np.array_equal((rows@rows.conj().T).real,np.eye(3))
g0=F(3,10)*4*16*40*2592/216
assert g0==9216 and g0.numerator**2<10**8
assert F(1,10**(321*3)) / g0 > F(9,10**968)
assert F(3,10**484) > F(1413,10**487)
r=F(1,10**50)
assert r**3/(1+r**6)<F(1,10**150)
print(json.dumps(dict(status='PASS',native_BB_operator_product_upper=int(g0),
    one_step_sufficient='G1>1e-158',two_step_sufficient='G2>1e-321',
    actual_short_time_lower_verified=False,actual_ABS_sign=False),indent=2))
