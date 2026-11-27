from itertools import product,combinations_with_replacement
from collections import Counter
from math import pi
from pathlib import Path
import hashlib,sys,json,numpy as np
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p))
from wilson_gauge import geometry,curvature
geo=geometry(6);coords,fw,bw=geo
U=np.zeros((6**4,4,4));U[:,:,0]=1
f,_=curvature(U,geo)
assert not np.any(f[:,3:])
shifts=Counter(tuple(sorted(min(x,6-x) for x in d)) for d in product(range(6),repeat=3))
assert set(shifts)==set(combinations_with_replacement(range(4),3)) and sum(shifts.values())==216
lookup={tuple(x):i for i,x in enumerate(coords)}
for d in shifts:
    plus=fw[:,0].copy();minus=bw[:,0].copy()
    for n,(t,x,y,z) in enumerate(coords):
        r=(x,y,z)
        if t==5:plus[n]=lookup[(0,)+tuple(int((r[i]+d[i])%6) for i in range(3))]
        if t==0:minus[n]=lookup[(5,)+tuple(int((r[i]-d[i])%6) for i in range(3))]
    assert np.array_equal(minus[plus],np.arange(len(coords))) and np.array_equal(plus[minus],np.arange(len(coords)))
modes=np.array(list(product(range(6),repeat=3)),float)
p3=modes*(2*pi/6); space_sum=np.cos(p3).sum(axis=1);spins=(np.sin(p3)**2).sum(axis=1)
def ap_log(d):
    p0=(2*pi*np.arange(6)[None,:]+pi+(p3*np.array(d)).sum(axis=1)[:,None])/6
    r=(4-space_sum[:,None]-np.cos(p0))**2+spins[:,None]+np.sin(p0)**2
    assert np.min(r)>0
    return float(3*np.log(r).sum())
base=ap_log((0,0,0))
v={str(k):dict(mult=shifts[k],ratio=float(np.exp(ap_log(k)-base))) for k in shifts}
wt=sum(a['mult']*a['ratio'] for a in v.values())/432
assert 1/432<=wt<=.5
print(json.dumps(dict(status='PASS',actual_twist_orbits=len(shifts),conditional_flat_AP_positive=True,
    conditional_flat_all_P_zero_analytically=True,flat_conditional_odd_zero_momentum_mass=wt,
    flat_original_magnetic_source_zero=True,actual_integrated_physical_p_phi=False,twist_checks=v),indent=2))
