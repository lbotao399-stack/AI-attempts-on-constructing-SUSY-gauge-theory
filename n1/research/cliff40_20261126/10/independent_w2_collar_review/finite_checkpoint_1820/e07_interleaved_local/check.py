from fractions import Fraction as F
from math import factorial
from pathlib import Path
from itertools import combinations
import hashlib,sys,json,numpy as np
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
for n,s in [('wilson_gauge.py','fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'),
            ('ward_sample.py','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d')]:
    assert hashlib.sha256((p/n).read_bytes()).hexdigest()==s
sys.path.insert(0,str(p))
from wilson_gauge import geometry,curvature
from ward_sample import BIVECTOR
geo=geometry(6);xyz,fw,bw=geo
sh=[]
for j in (1,2,3):
    U=np.zeros((6**4,4,4));U[:,:,0]=1
    U[0,1]=0; U[0,1,j]=1
    field,_=curvature(U,geo)
    f=np.einsum('xpi,pb->xib',field[:216,3:],BIVECTOR[3:,2,2:]).conj().reshape(-1)
    sh.append(f)
real_gram=np.array([[sum((x*y.conj()).real) for y in sh] for x in sh])
assert np.array_equal(real_gram,2*np.eye(3))
touch=0
for x in range(216):
    for i,j in combinations((1,2,3),2):
        touch+=(0,1) in ((x,i),(int(fw[x,i]),j),(int(fw[x,j]),i),(x,j))
assert touch==4
def exp_hi(t,k=256):
    q=F(t,k+1); assert 0<q<1
    return sum(F(t)**i/factorial(i) for i in range(k+1))+F(t)**k/factorial(k)*q/(1-q)
t=32
I2_lo=sum(F(16)**(2+2*k)/(factorial(k)*factorial(k+2)) for k in range(65))
J_lb=F(12,32**2)*I2_lo/exp_hi(32)
assert J_lb>F(7,10**4)
assert exp_hi(64)<10**28
d=F(1)
from itertools import product
for v in product((2,1,-1,-2,-1,1),repeat=3):d*=(1-F(sum(v),8))**6
assert d>F(1,10**31)
LB=F(4,5)**2*(d/8)**2*F(1,10**28)*F(7,10**4)
assert LB>F(1,10**96)
print(json.dumps(dict(status='PASS',native_spatial_touch=touch,
    source_real_gram=real_gram.tolist(),conditional_retained_integral_lower='1e-96',
    gaussian_local_update_rank_upper=24,pinned_outside='all other spatial links identity',
    actual_global_thermal_Z_certified=False),indent=2))
