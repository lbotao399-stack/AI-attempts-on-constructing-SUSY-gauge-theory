from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import csv,sys,json
exec(Path('native48_orbit_shell_sixth_interface89_exact.py').read_text().split('def terms')[0])
D=Path('if90-join')
def terms(n,r,q):
 a=raw((D/f'{q}-near{r}-{n}.csv') if q else f'if89-near{r}-{n}.csv',n)
 b=raw((D/f'{q}-det{r}-{n}.csv') if q else f'if89-det{r}-{n}.csv',n)
 Z=K=S=T=(Q(0),)*2
 for i in a:
  az,ak,ass,at=a[i];bz,bk,bss,bt=b[i]
  Z=add(Z,mul(az,bz))
  K=add(K,add(mul(ak,bz),mul(az,bk)))
  S=add(S,add(mul(ass,bz),mul(az,bss)))
  T=add(T,add(add(mul(at,bz),mul(ass,bk)),add(mul(ak,bss),mul(az,bt))))
 return Z,K,S,T
def rebase(raw,center):
 Z,K,S,T=raw
 K,T=sub(K,mul(Z,(center,center))),sub(T,mul(S,(center,center)))
 S,T=add(S,mul(Z,(7,7))),add(T,mul(K,(7,7)))
 return Z,K,S,T
def metrics(R,center):
 Z,K,S,T=rebase(R,center)
 base=(div(K,Z),div(S,Z),div(T,Z))
 return (*base,sub(base[2],mul(base[0],base[1])))
def show(r):return [list(map(float,x)) for x in r]
def out(r):return [[str(v) for v in x] for x in r]
if sys.argv[1]=='pilot':
 orig=terms(125,11100,None); new=terms(125,11100,'pole'); six=terms(125,11100,'p6')
 assert all(max(d[0],e[0])<=min(d[1],e[1]) for d,e in zip(orig,new)), 'pinned pole does not close'
 print('old at pinned q (e0) shares all four original raw interval overlaps',show(metrics(new,Q(1144))), flush=True)
 print('genuine shared-q two-arm nominal at q=.6 with first retained old rank only',show(metrics(six,Q(1144))), flush=True)
 print('relative raw Z old→new(q=.6)',show((div(six[0],orig[0]),)), flush=True)
else:
 n,r=int(sys.argv[1]),int(sys.argv[2])
 terms_to_use=[11100,21100,12100,11200,11110,11120,11101,11102][:int(sys.argv[3])]
 V=[(Q(0),)*2]*4
 node_lines=(D/f'n{r}.weights').read_text().splitlines()
 assert [x.split()[0] for x in node_lines]==[f'n{r}-{i:02}' for i in range(1,r+1)]
 for ln in node_lines:
  q,*p=ln.split();p=list(map(Q,p));w=tuple(p[:2]);k=tuple(p[2:])
  for ran in terms_to_use:
   rawj=terms(n,ran,q); z,b,s,t=rawj
   vals=[mul(z,w),add(mul(b,w),mul(z,k)),mul(s,w),add(mul(t,w),mul(s,k))]
   V=[add(x,y) for x,y in zip(V,vals)]
 print('native radial reference metrics K/Z recentered,S/Z recentered,T/Z recentered,mixed, ranks',len(terms_to_use),show(metrics(V,Q(1144))))
 (D/f'n{r}-{len(terms_to_use)}-{n}.json').write_text(json.dumps(out(V)))
