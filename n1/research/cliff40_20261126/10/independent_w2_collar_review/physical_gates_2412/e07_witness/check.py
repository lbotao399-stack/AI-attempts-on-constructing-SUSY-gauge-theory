from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from collections import defaultdict
from math import comb
import hashlib,sys,json,numpy as np
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p));from wilson_gauge import geometry
x,f,b=geometry(6); L={tuple(a):i for i,a in enumerate(x.tolist())}
for i,(t,s,y,z) in enumerate(x.tolist()):
    if t==5:f[i,0]=L[(0,(s+1)%6,y,z)]
    if t==0:b[i,0]=L[(5,(s-1)%6,y,z)]
for j,k in combinations(range(4),2):assert np.array_equal(f[f[:,j],k],f[f[:,k],j])
classes=defaultdict(set);num=defaultdict(int)
for i,a in enumerate(x.tolist()):
    links=set();plist=[]
    for j,k in combinations(range(4),2):
        P={(i,j),(int(f[i,j]),k),(int(f[i,k]),j),(i,k)}
        assert len(P)==4
        plist.append((P,(int(f[i,j]),k))); links.update(P)
    assert len(links)==16
    for j,(P,key) in enumerate(plist):
        assert key in P and all(key not in Z for k,(Z,v) in enumerate(plist) if k!=j)
    color=tuple(v%2 for v in a)
    assert classes[color].isdisjoint(links)
    classes[color].update(links);num[color]+=1
assert len(classes)==16 and list(set(num.values()))==[81]
eta=F(353,1620000)
assert F(999,1000)**2<1-2*eta
assert F(21,1000)**2>2*eta and F(410,1000)**2>768*eta
good_upper=F(1296)*(F(431,999)**2)
assert good_upper<F(242)
bad=1296-241; need=(bad+15)//16
assert bad==1055 and need==66
eps=F(1,24)
p_site=F(16)/eps**2*(F(1,4)+eps)**12
assert p_site<F(1,250)
union=16*comb(81,66)*p_site**66
k=0
while union<F(1,10**(k+1)):k+=1
assert k>=145
assert F(9,10)**2>F(3,4) # flat AP gap 1−sqrt3/2 > 1/10.
print(json.dumps(dict(status='PASS',odd_screw=[1,0,0],V=1296,
    unique_Haar_closure_variables_per_site=6,independent_color_classes=16,sites_per_class=81,
    negative_sign_necessary_local_weak_sites=bad,required_weak_sites_in_some_class=need,
    distinct_links_per_witness_site=16,ambient_eta=str(eta),local_Qmin_threshold='1/4',
    site_Haar_upper=float(p_site),raw_Haar_union_upper=f'1e-{k}',
    flat_AP_false_positive_for_weak_loop_witness=True,normalized_signed_weight_certified=False),indent=2))

