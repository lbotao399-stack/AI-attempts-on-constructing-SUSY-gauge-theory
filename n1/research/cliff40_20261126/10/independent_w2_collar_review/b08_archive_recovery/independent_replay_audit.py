import collections, gzip,hashlib,json,zlib,math
from fractions import Fraction as F
raw=gzip.decompress(open('bounded-first294.rows.gz','rb').read())
assert hashlib.sha256(raw).hexdigest()=='1a206b7050da79d3410791aa82dc4e93304eead3d65b5663985f7a03c8303ff6'
rs={}
for l in raw.splitlines():
    j,crc=l.rsplit(b' ',1); assert zlib.crc32(j)==int(crc)
    r=json.loads(j); key=r['seed'],r['step']; assert key not in rs; rs[key]=r
out=json.load(open('replay_retained_receipt.json')); ys={(y['seed'],y['step']):y for y in out['rows']}
assert len(ys)==len(rs)==1180 and set(ys)==set(rs)
assert all(r['job']==rs[(k[0],0)]['job'] and r['source_sites']==[0,21,111,126] and r['side']==6 and r['kind']=='bounded_ward' for k,r in rs.items())
for seed in sorted({k[0] for k in rs}):
    ar=[rs[seed,i] for i in range(295)]; yr=[ys[seed,i] for i in range(295)]
    n=collections.Counter((a['proposal'],a['accepted']) for a in ar)
    m=ar[0]['masses']; assert all(F(x)<F(-1,2592) for x in m)
    for i,(a,y) in enumerate(zip(ar,yr)):
        assert all(a[k]==y[k] for k in ['proposal','accepted'])
        assert all(math.isfinite(q) and 0<abs(q)<=1 for q in a['signed_weight'])
        if not a['accepted']:
            assert all(a[k]==ar[i-1][k] for k in ('wilson_price','log_envelope','signed_weight','signed_channels'))
            assert all(y[k]==yr[i-1][k] for k in ('field_sha256','absmin_temporal_scalar','lines_above_small_angle_threshold'))
    print(seed,ar[0]['job'],ar[0]['beta'],m,dict(n),'max_lines',max(y['lines_above_small_angle_threshold'] for y in yr),'failing lines min',216-max(y['lines_above_small_angle_threshold'] for y in yr),'negative count', [sum(a['signed_weight'][j]<0 for a in ar) for j in range(3)],'weighted signed sum',[round(math.fsum(a['signed_weight'][j] for a in ar),9) for j in range(3)])
print('max price discrepancy',max(y['price_error'] for y in ys.values()))
