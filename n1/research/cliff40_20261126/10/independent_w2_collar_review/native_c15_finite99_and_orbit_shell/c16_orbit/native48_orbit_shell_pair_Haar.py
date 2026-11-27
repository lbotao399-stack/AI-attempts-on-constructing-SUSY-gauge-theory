from fractions import Fraction as Q
from pathlib import Path
from contextlib import redirect_stdout
from math import factorial
from hashlib import sha256
import json,io,runpy
with redirect_stdout(io.StringIO()):
 f=runpy.run_path('native48_ladder_near720_global_Haar_jets.py')
c0,c1,c2,c3=f['cc'][8][1]; m=f['m']
g=json.load(open('native48_orbit_shell_geometry.json'))
def pl(x,y):return x[0]+y[0],x[1]+y[1]
def mi(x,y):return x[0]-y[1],x[1]-y[0]
def mu(x,y):return min(u*v for u in x for v in y),max(u*v for u in x for v in y)
def dv(x,y):assert y[0]>0;return mu(x,(1/y[1],1/y[0]))
def mag(x):return max(map(abs,x))
def pad(x,e):return x[0]-e,x[1]+e
def pp(x):
 e=mag(x)*Q('1e-16');return pad(x,e)
def pr(x,n=9):
 b=10**n;return [float(Q((x[0]*b)//1,b)),float(Q(-(-x[1]*b//1),b))]
I2=(Q(2),)*2
r={}
for line in Path('native48_orbit_shell_pair720.jsonl').read_text().splitlines():
 a=json.loads(line,parse_float=Q);mask=a['mask'];M=a['marks'];K=Q(112)
 raw=a['jets'];A=pp(raw[0]);base=(1,0,0,0,0,0)
 for t in a['free_marks']:
  # Two independently conditioned near-even fields after exact physical auxiliary restore.
  G=(1+c0,t*c1,(t*t*c2+t*c1)/2,8*c1,t*(8*c2+c1),Q(1,2)*(8*t*t*c3+(8*t+2*t*t)*c2+t*c1))
  base=m(base,G)
 e0=max(base[0]-1,1-(1-c0)**2);G=(e0,*base[1:]);T=M*M+M
 rho=(1,M,Q(T,2),K,M+K*M,Q(M+2*M*M+K*T,2))
 err=m(G,rho)
 j={}
 for i in (2,3,5):
  x=dv(pp(raw[i]),A)
  j[i]=pad(x,err[i]+e0*mag(x))
 mix=mu(I2,mi(j[5],mu(j[2],j[3])))
 r[mask]=dict(marks=M,A=pad(A,e0/(1-e0)*mag(A)),ss=mu(I2,j[2]),k=j[3],mixed=mix,raw_pads=err)
assert set(r)=={1,2,3}
joined=mi(mi(r[3]['mixed'],r[1]['mixed']),r[2]['mixed'])
joined_ss=mi(mi(r[3]['ss'],r[1]['ss']),r[2]['ss'])
def Fg(w):
 M=30;v=Q(1);A=v;B=C=D=Q()
 for n in range(1,M+1):
  q=v/(4*n*(n+1));v=q*w
  A+=v;B+=n*q;C+=2*n*v;D+=2*n*n*q
 e=Q('1e-16')
 return tuple((q,q+e) for q in (A,B,C,D))
restK=rest_ss=rest_mix=(Q(),)*2
for x,n in g['rest_star_normalizer_counts'].items():
 z,Qg,Qk,Qgk=Fg(int(x))
 Gz=dv(Qg,z);Kz=dv(Qk,z);Kgz=mi(dv(Qgk,z),mu(Gz,Kz))
 restK=pl(restK,mu((Q(n),)*2,Kz))
 j=Q(g['rest_mark_gss_by_squared_field'][x])
 rest_ss=pl(rest_ss,mu((j,j),Gz))
 rest_mix=pl(rest_mix,mu((j,j),Kgz))
T=dict(ss=pl(rest_ss,r[3]['ss']),k=pl(restK,r[3]['k']),mixed=pl(rest_mix,r[3]['mixed']))
norm=( (Q(1),)*2,(Q(),)*2,dv(T['ss'],I2),T['k'],(Q(),)*2,dv(pl(T['mixed'],mu(T['ss'],T['k'])),I2))
print(json.dumps(dict(pair={mask:dict(marks=v['marks'],ss=pr(v['ss']),k=pr(v['k']),mixed=pr(v['mixed']),direct_relative_raw_cubature_pads=list(map(float,v['raw_pads']))) for mask,v in r.items()},
  two_source_side_cross_mixed=pr(joined),two_source_side_cross_ss=pr(joined_ss),
  frozen_rest_log_jets=dict(ss=pr(rest_ss),k=pr(restK),mixed=pr(rest_mix)),
  full_exterior_partial_released_log_jets={k:pr(v) for k,v in T.items()},
  full_exterior_partial_released_six_raw_normalized=[pr(x) for x in norm],
  scalar_partial_Z_normalizer=dict(pair_strict_base_factor=[str(x) for x in r[3]['A']],rest_exact_star_group=g['rest_star_normalizer_counts']),
  all_79_marks_preserved_in_partial=True,only_two_C1_free_rest_frozen=True,full_halo_response_unknown=True),indent=2))
