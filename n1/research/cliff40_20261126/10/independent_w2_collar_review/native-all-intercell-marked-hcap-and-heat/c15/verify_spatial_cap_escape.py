from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
p=Path(__file__).resolve().parent
f=p/'radial540.py'
assert sha256(f.read_bytes()).hexdigest()=='4facbc13771fc831299bfe6a8fb44ad1bf1c1ee0f2e42a603223401fe8cd5b7b'
d={'__file__':str(f)};exec(compile(f.read_bytes(),str(f),'exec'),d)
Q,up,exp_int=(d[k] for k in ('Q','up','exp_int'))
N=F(2592,1295)
eps=F(1,10**8)
theta_lo=2*eps
theta_hi=F(1,20)
assert theta_lo<theta_hi
slope=48+8*N
assert slope<65
assert 1-theta_hi**2/6>F(99,100)
local=F(exp_int(up(slope*(theta_hi+theta_lo)),True),Q)*(theta_lo/theta_hi)**3/F(99,100)**2
assert local<F(2,10**18)
transfer=F(1006,1000)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2
assert transfer*12*local<F(3,10**17)
assert transfer*local**12<F(1,10**212)
print('PASS actual spatial old-cap conditional factor (before cap/noise transfer)',float(local))
print('PASS any of 12 old cap bounds <3e-17; true old/new positive restricted partition ratio <1e-212')
