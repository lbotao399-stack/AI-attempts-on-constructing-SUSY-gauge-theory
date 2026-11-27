import gzip,json,hashlib,zlib,sys,statistics as st
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from math import fsum
p=Path(sys.argv[1])
assert hashlib.sha256(p.read_bytes()).hexdigest()=='022f2d3b67d24305f4e997787d1d562782e800c046acc57e4837ca64a23ce809'
raw=gzip.decompress(p.read_bytes())
assert hashlib.sha256(raw).hexdigest()=='109a969cc231a7fe30fc54d1bea6abd163c2163e984fa329a2f32b7682c2ca81'
g=defaultdict(list);orig=[]
for line in raw.splitlines():
 b,c=line.rsplit(b' ',1);assert zlib.crc32(b)==int(c);r=json.loads(b)
 if r['kind']!='batch' or r['beta']!=8 or abs(r['base']['m']+1/5184)>1e-12:continue
 assert r['batch_size']==32 and r['negative_base_states']==0
 a=r['sum_signed_base_channels'][1]; ts=(a[1][1],a[2][1]);g[r['seed']].append((r['step'],sum(ts)/32))
 orig+=list(ts)
for seed,seq in sorted(g.items()):
 seq.sort()
 v=[y for _,y in seq];m=st.mean(v); n=len(v)
 assert [k for k,_ in seq]==list(range(32,n*32+1,32))
 c=[y-m for y in v];den=sum(x*x for x in c)
 corr=lambda k:sum(c[i]*c[i+k] for i in range(n-k))/den
 b=32
 ds=[st.mean(v[:i]+v[i+b:]) for i in range(0,n-b+1,b)]
 bs=[st.mean(v[i:i+b]) for i in range(0,n-b+1,b)]
 print(seed,'n',n,'mean',m,'lag1,4',corr(1),corr(4),'block32',min(bs),max(bs),'delete32',min(ds),max(ds))
n=len(orig);u=F(1,2**53);den=32768
exact=sum(map(F,orig))/den
bf=(n+1)*u/(1-(n+1)*u)*sum(abs(F(x)) for x in orig)/den
assert abs(F(sum(orig)/den)-exact)<=bf
print('all mean',float(exact),'naive IEEE arithmetic cap',float(bf),'printed actual error',float(abs(F(sum(orig)/den)-exact)))
