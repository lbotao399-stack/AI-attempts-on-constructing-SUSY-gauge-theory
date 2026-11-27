import argparse,gzip,json,hashlib,zlib,collections,sys
import numpy as np
from math import log
from pathlib import Path
ARCHIVE_SHA="d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806"
GEOMETRY_SHA="4587858b948e0cce62fec8cb1c2c9b8a69d11d916b3b39aa87d0826580791dbb"
ap=argparse.ArgumentParser(description="Conditional numerical sensitivity; no output files")
ap.add_argument("archive",type=Path)
ap.add_argument("geometry",type=Path)
a=ap.parse_args()
def load_pinned(p, expected, name):
    data=p.read_bytes()
    if hashlib.sha256(data).hexdigest()!=expected:
        ap.error(name+" SHA-256 mismatch")
    return data
p=load_pinned(a.archive,ARCHIVE_SHA,"archive")
g=load_pinned(a.geometry,GEOMETRY_SHA,"geometry")
groups=collections.defaultdict(list)
for l in gzip.decompress(p).splitlines():
    raw,crc=l.rsplit(b' ',1);assert zlib.crc32(raw)==int(crc);x=json.loads(raw);groups[x['seed']].append(x)
V=6**4
def rng_sweep(rng,fraction):
    for _ in rng.permutation(8):
        n=V//2 if fraction==1 else np.count_nonzero(rng.random(V//2)<fraction)
        rng.standard_normal((n,3));rng.random(n)
u_max=0;stats=collections.defaultdict(list)
geom={(r[0],r[1]):r[3] for r in json.loads(g)['rows']}
partial=collections.defaultdict(lambda: dict(pass_w=0.,fail_w=0.,pass_n=0,fail_n=0,unknown_logs=[]))
m=-1/2592; log_cap=6*V/2*log((4+m)**2+4)
for seed,a in groups.items():
    start=a[0]; rng=np.random.default_rng(seed)
    if start['hot']:rng.standard_normal((V,4,4))
    for q in range(start['pure_sweeps']):rng_sweep(rng,1)
    prev=start
    for b in a[1:]:
        assert b['step'] == prev['step']+b['batch_size']
        loss=[]
        for q in range(b['batch_size']):
            rng_sweep(rng,b['fraction']);loss.append(-log(rng.random()))
        k=b['accepted']
        # Across j transitions, at most k accepted; future can force at least
        # k-(32-j) accepts, but lower bound needs only upper number accepted.
        max_loss=sum(sorted(loss,reverse=True)[:k])
        lower=prev['base']['log_abs_pf']-max_loss
        assert b['base']['log_abs_pf']+1e-10>=lower
        stats[b['beta']].append((lower,max_loss,b['step'],seed))
        c=partial[b['beta']]
        e=[e for e in b['endpoints'] if e['m']==m]; assert len(e)==1
        status=geom.get((seed,b['step']))
        n=b['batch_size']
        if status in ('pass','fail'):
            c[status+'_w']+=float(np.exp(e[0]['log_abs_pf']-b['base']['log_abs_pf']))
            c[status+'_n']+=1; n-=1
        c['unknown_logs'].append(log_cap-lower+log(n))
        prev=b


out={}
for beta,c in sorted(partial.items()):
    logU=float(np.logaddexp.reduce(c.pop('unknown_logs')))
    logTotal=float(np.logaddexp(logU,log(c['pass_w']+c['fail_w'])))
    c.update(log10_unknown_weight_cap=logU/log(10),log10_lower=(log(c['pass_w'])-logTotal)/log(10) if c['pass_w'] else None,log10_one_minus_upper=(log(c['fail_w'])-logTotal)/log(10))
    out[beta]=c
    c["blocks"]=len(stats[beta])
    c["min_logged_base_lower"]=min(stats[beta])[0]
    c["max_uniform_log_loss"]=max(q[1] for q in stats[beta])
    c["max_log_relative_weight_cap"]=log_cap-c["min_logged_base_lower"]
print(json.dumps(dict(
    scope="Conditional on matching replay RNG, ideal MH (or a separately audited error budget), raw Wilson Pf; no outward-rounded intervals or stationary inference",
    original_numpy_version_verified=False,
    replay_python=sys.version.split()[0], replay_numpy=np.__version__,
    bit_generator=np.random.default_rng().bit_generator.__class__.__name__,
    input_archive_sha256=ARCHIVE_SHA,input_geometry_sha256=GEOMETRY_SHA,
    log_target_pf_cap=log_cap,stats=out),indent=2))
