from fractions import Fraction as F
from pathlib import Path
import numpy as np,hashlib,sys,json
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
for n,s in [('wilson_gauge.py','fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'),
            ('ward_sample.py','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d')]:
    assert hashlib.sha256((p/n).read_bytes()).hexdigest()==s
sys.path.insert(0,str(p))
from wilson_gauge import geometry,curvature,adjoint
from ward_sample import BIVECTOR
geo=geometry(6);xyz,fw,bw=geo
for x in range(216):
    nb=[int(z) for i in (1,2,3) for z in (fw[x,i],bw[x,i])]
    assert len(set(nb))==6 and x not in nb
    for i in (1,2,3): assert bw[fw[x,i],i]==fw[bw[x,i],i]==x
uv=[]
for s in (1,-1):
    U=np.zeros((6**4,4,4)); U[:,:,0]=1
    U[0,1]=[3/5,0,0,s*4/5]
    Fcl,_=curvature(U,geo)
    assert np.array_equal(Fcl[:216,3:,:2],np.zeros((216,3,2)))
    rot=adjoint(U[0,1])
    assert np.max(abs(rot[:,2]-[0,0,1]))<1e-15 and np.max(abs(rot[2]-[0,0,1]))<1e-15
    f=np.einsum('xpi,pb->xib',Fcl[:216,3:],BIVECTOR[3:,2,2:]).conj()
    uv.append(f)
assert np.array_equal(uv[0],-uv[1]) and np.count_nonzero(uv[0])>0
q=1296
assert F(19,16)**(q//2)<10**49
assert F(486,54*7)>1
assert F(4,5)**8*F(1,10**93)/(486**2*10**49)>F(1,10**149)
print(json.dumps(dict(status='PASS',q=q,trace_doubled_over_2q='19/16',F11_uniform_cap='1e49',
    full_source_norm_over_Zs3_floor='1e-149',original_negative_cross_configuration=True,
    original_thermal_Z_certified=False),indent=2))
