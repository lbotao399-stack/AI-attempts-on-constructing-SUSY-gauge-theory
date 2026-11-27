from decimal import Decimal as D, getcontext
from pathlib import Path
from collections import defaultdict
import gzip,json,zlib,hashlib,sys
getcontext().prec=45
def raw(path):
 b=gzip.decompress(Path(path).read_bytes()); print(Path(path).name,hashlib.sha256(b).hexdigest())
 for l in b.splitlines():
  s,c=l.rsplit(b' ',1);assert zlib.crc32(s)==int(c)
  yield json.loads(s,parse_float=D)
def ts(a):
 return a[1][1][1]+a[1][2][1]
def ratio(x,y):return None if not y else str(x/y)[:19]
files=sys.argv[1:]
pins=('7885ac4479148c5cfbe248c382ae74bae88ee3643dbab390e95f94ee110acd4d',
      'd9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806',
      '022f2d3b67d24305f4e997787d1d562782e800c046acc57e4837ca64a23ce809')
assert len(files)==3
assert all(hashlib.sha256(Path(f).read_bytes()).hexdigest()==h for f,h in zip(files,pins))
g=defaultdict(list); near=defaultdict(list);ends=defaultdict(list)
for r in raw(files[0]):
 assert len(r['signed_channels'])==len(r['signed_weight'])==3
 if r['step']==0:continue
 for m,w,a in zip(r['masses'],r['signed_weight'],r['signed_channels']):
  g[r['seed'],m].append((ts(a),w))
for k,rs in sorted(g.items()):
 if k[1] not in ('-3/4','-7/8'):continue
 s=sum(x for x,y in rs);w=sum(y for x,y in rs); z=sum(abs(y) for x,y in rs)
 print('bounded center',k,len(rs),'magnitude sign fraction',ratio(w,z),'TS/W ratio',ratio(s,w))
for p in files[1:]:
 for r in raw(p):
  if r['kind']!='batch' or r['beta']!=8:continue
  b=r['base']; key=(Path(p).name,tuple(r.get('source_sites',[0])),b['m'])
  n=r['batch_size']; q=n-2*r['negative_base_states']
  near[key].append((n,q,ts(r['sum_signed_base_channels'])))
  for e in r['endpoints']:
   ends[key+(e['m'],)].append((e['log_abs_pf']-b['log_abs_pf'],e['sign'],ts(e['channels'])))
for k,rs in near.items():
 n,q,s=(sum(x[i] for x in rs) for i in range(3))
 print('base',k,len(rs),n,q,'TS',ratio(s,q))
for k,rs in ends.items():
 m=max(x for x,y,z in rs); a=[((x-m).exp()*y,z) for x,y,z in rs]
 print('endpoint',k,len(rs),'signed ratio',ratio(sum(w*z for w,z in a),sum(w for w,z in a)))
