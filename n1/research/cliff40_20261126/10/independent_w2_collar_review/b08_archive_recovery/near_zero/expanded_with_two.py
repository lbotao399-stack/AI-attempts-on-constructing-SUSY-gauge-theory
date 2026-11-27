import gzip,json,hashlib,zlib,collections
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from wilson_gauge import geometry,initial,sweep,curvature,mul
arc=Path('ward-a8-first.rows.gz').read_bytes()
assert hashlib.sha256(arc).hexdigest()=='d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806'
data=collections.defaultdict(dict)
for ln in gzip.decompress(arc).splitlines():
    raw,crc=ln.rsplit(b' ',1); assert zlib.crc32(raw)==int(crc)
    a=json.loads(raw); assert a['step'] not in data[a['seed']];data[a['seed']][a['step']]=a
r=json.loads(Path('bounded_checkpoint_receipt.json').read_text())
known=collections.defaultdict(dict)
for a in r['leading_checkpoints']: known[a['seed']][a['step']]=set() if a['all_accepted'] else set(range(1,33))
a=r['ambiguity']; assert a['possibilities']==32 and a['best_price_discrepancy']<1e-12<a['second_best_price_discrepancy']
known[a['seed']][a['step']]={a['selected_rejection_step']}
frontier=json.loads(Path('one_reject_frontier_receipt.json').read_text())
assert len(frontier)==27 and all(r['status']=='UNIQUE_NUMERICAL' and len(r['selected_rejections'])==1 for r in frontier)
for r in frontier:
    assert r['best'][0]<1e-12<r['second'][0]
    known[r['seed']][r['step']]=set(r['selected_rejections'])
two=json.loads(Path('two_reject_700050_receipt.json').read_text())
assert two['possibilities']==496 and two['best'][0]<1e-12<two['second'][0] and len(two['best'][1])==2
known[two['seed']][two['step']]=set(two['best'][1])


g=geometry(6); x0=np.flatnonzero(g[0][:,0]==0); cut=np.cos(11*np.pi/24)
def geom(u):
    x=x0; q=np.zeros((len(x),4));q[:,0]=1
    for j in range(6):q=mul(q,u[x,0]);x=g[1][x,0]
    assert np.array_equal(x,x0)
    return float(np.min(np.abs(q[:,0])/np.linalg.norm(q,axis=1)))
I=collections.defaultdict(collections.Counter)
rows=[]
starts={r['seed']:r for r in json.loads(Path('near_zero_start_receipt.json').read_text())['rows']}
for seed,steps in sorted(data.items()):
    a=steps[0]; beta=a['beta']; rng=np.random.default_rng(seed);u=initial(6,rng,a['hot'])
    I[beta]['starts']+=1;I[beta]['start_pass']+=int(starts[seed]['threshold_eligible_numerical'])
    if seed in known:
        for j in range(a['pure_sweeps']):sweep(u,g,beta,rng)
        assert bool(geom(u)>=cut+1e-10)==starts[seed]['threshold_eligible_numerical']
    for step,b in sorted(steps.items()):
        if step==0:continue
        I[beta]['all_residence']+=b['batch_size'];I[beta]['known_negative']+=b['negative_base_states']
        if step not in known[seed]:continue
        assert set(range(32,step+1,32)).issubset(known[seed])
        assert b['batch_size']==32 and not b['negative_base_states']
        for j in range(1,33):
            trial=u.copy();sweep(trial,g,beta,rng,b['fraction']);rng.random()
            if j not in known[seed][step]:u=trial
            z=geom(u); status='pass' if z>=cut+1e-10 else 'fail' if z<=cut-1e-10 else 'boundary'
            I[beta][status]+=1;rows.append([seed,step-32+j,z,status])
        assert abs(curvature(u,g)[1]/(6*len(u))-b['base']['plaquette_price'])<1e-12
for beta,d in sorted(I.items()):
    n=d['all_residence']; print(beta,dict(d),'archive coverage bounds',str(F(d['pass'],n)),str(1-F(d['fail'],n)))
Path('expanded_with_two_rows.json').write_text(json.dumps(dict(threshold=float(cut),summary=I,rows=rows),indent=2)+'\n')
