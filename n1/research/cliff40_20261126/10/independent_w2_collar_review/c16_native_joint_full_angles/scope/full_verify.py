from fractions import Fraction as Q
from math import comb
from pathlib import Path
from hashlib import sha256
import json,csv
D=Path('ifleft74-tilt-tensor')
v=Path('ifleft74-tilt-tensor/verify.py').read_text()
exec(v[v.index('source='):v.index('R={}')])
v=Path('ifleft74-nonaxial/verify.py').read_text()
exec(v[v.index('def plus('):v.index('def lp(')])
exec(v[v.index('def pm('):v.index('raw=')])
labels=('z','x','y','diag')
def mulc(u,b):return [sc(q,b) for q in u]
def combp(a,b,scale):return [add(x,sc(y,scale)) for x,y in zip(a,b)]
M={}
hulls=[]
for s in (0,1):
 X,Y=[rd(D/f'cont{s}-{n}.csv',s) for n in (125,131)]
 assert set(X)==set(Y)=={f'bern{i}-{k}' for i in range(13) for k in labels}
 box={k:[[common(x,y) for x,y in zip(X[f'bern{i}-{k}'],Y[f'bern{i}-{k}'])] for i in range(13)] for k in labels}
 # Every independent original 2-angle fixture agrees with actual rational-curve replays.
 for q,t in [(0,Q(1)),(1+s,Q(1,3))]:
  for n in (125,131):
   E=rd(D/f'raw{q}-{n}.csv',q)
   for k in labels:
    w=E[k]
    for j in range(6):common(pv([p[j] for p in box[k]],t),sc(w[j],(1+t*t)**6))
 # Check t=0 z direction against independent previously joined aligned endpoint.
 for n in (125,131):
  old=rd(Path(f'ifleft74-loop/join0-{n}.csv'))
  for a,b in zip(box['z'][0],old['parallel' if s==0 else 'reverse']):common(a,b)
 raw_z=[box['z'][i][0] for i in range(13)]
 raw_k=[box['z'][i][1] for i in range(13)]
 Df=[sum(Q(comb(6,j)*comb(i,2*j),comb(12,2*j)) for j in range(i//2+1)) for i in range(13)]
 for i in range(13):
  for k in labels:
   raw_z[i]=common(raw_z[i],box[k][i][0]);raw_k[i]=common(raw_k[i],box[k][i][1])
 Z0=raw_z[0][0];assert Z0>0
 uniform=[Q('1.01e-9')*Df[i] for i in range(13)]
 def norm(t):return [pad(div(q,(Z0,Z0)),uniform[i]) for i,q in enumerate(t)]
 z=norm(raw_z);k=norm(raw_k)
 assert all(v[0]/d>Q('.9998') and v[1]/d<Q('1.0002') for v,d in zip(z,Df))
 num={}
 for a in labels:
  S,Mx,U,T=[norm([b[j] for b in box[a]]) for j in range(2,6)]
  polys=(triple(T,z,z),triple(k,U,z),triple(S,Mx,z),triple(S,S,k))
  num[a]=[add(sub(sub(a,b),sc(c,2)),sc(d,2)) for a,b,c,d in zip(*polys)]
 denom=triple(z,z,z)
 assert all(x[0]>0 for x in denom)
 off=combp(combp(num['diag'],num['x'],Q(-1,2)),num['z'],Q(-1,2))
 rows=[num['y']]+[combp(num[h],off,sign) for h in ('x','z') for sign in (-1,1)]
 Gersh=max(div(x,d)[1] for row in rows for x,d in zip(row,denom))
 native=Gersh+Q('.00115')
 assert native<Q('-2.18')
 for a in labels:
  if a=='diag':continue
  hull=[div(x,d) for x,d in zip(num[a],denom)]
  hulls.append((a,min(x[0] for x in hull),max(x[1] for x in hull)))
 M[s]=dict(all_source_directions_entire_half=True,finite_upper_outward=ul(Gersh),physical_upper_outward=ul(native),all_raw_coefficient_overlaps=True,direct_fixture_crosschecks=True,offdiag_upper_outward=ul(max(max(map(abs,div(v,d))) for v,d in zip(off,denom))))
 print(s,M[s])
gapH=(min(r[1] for r in hulls if r[0]=='x')-max(r[2] for r in hulls if r[0]=='z')-Q('.00230'),
      max(r[2] for r in hulls if r[0]=='x')-min(r[1] for r in hulls if r[0]=='z')+Q('.00230'))
assert gapH[0]>Q('.088')
gap=[ul(-gapH[0]).removeprefix('-'),ul(gapH[1])]
q={'transverse_minus_aligned_physical_outward':gap,'scope' :'actual eight-odd cyclic restricted left C16; all unit source axes and all p2 relative angles at fixed original quartet radials; other 66 remain held; no wider closure','branches':M,'raw_coeff_order':12,'normalized_response_degree':36,'direct_xz_azimuth_controls':True,'evidence':{str(D/f):sha256((D/f).read_bytes()).hexdigest() for f in ('coeff.inc','continuum.inc','continuum.cpp','cont0-125.csv','cont1-125.csv','cont0-131.csv','cont1-131.csv')},'aligned_transverse_gap_strict_every_p2':max(r[2] for r in hulls if r[0]=='z')+Q('.00115')<min(r[1] for r in hulls if r[0]=='x')-Q('.00115')}
(D/'continuum_verified.json').write_text(json.dumps(q,indent=2)+'\n')
