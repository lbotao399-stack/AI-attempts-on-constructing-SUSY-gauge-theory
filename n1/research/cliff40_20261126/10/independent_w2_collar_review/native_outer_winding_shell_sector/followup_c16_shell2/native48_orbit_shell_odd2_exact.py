from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json
D=json.load(open('native48_orbit_shell_hypergraph.json'))
# Elementary entire-series remainder, relative to positive physical F or direct exp at the real base.
j=25
for p in range(3):
 first=Q(2*j*factorial(j)*64**(j-p),factorial(j-p)*4**j*factorial(j)*factorial(j+1))
 assert first/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
j=49
assert Q(21*4*j**3*3**j,factorial(j))/(1-Q(3,j+1)*Q(j+1,j)**3)<Q('1e-30')
# Track Taylor coefficients in (1,s,s²,k−1,s(k−1),s²(k−1)), then double raw s² entries.
def m(A,B):
 return tuple(sum(A[i]*B[n-i] for i in range(6) if 0<=n-i<6 and i//3+(n-i)//3<2 and i%3+(n-i)%3<3) for n in range(6))
r=tuple(map(Q,(1,8,36,8,72,356)));rp=tuple(x+Q('2e-14') for x in r)
u=v=(1,0,0,0,0,0)
for t in range(12):u=m(u,r);v=m(v,rp)
eps=tuple(y-x for x,y in zip(u,v))
def pl(x,y):return x[0]+y[0],x[1]+y[1]
def mi(x,y):return x[0]-y[1],x[1]-y[0]
def mu(x,y):
 w=[a*b for a in x for b in y];return min(w),max(w)
def dv(x,y):assert y[0]>0;return mu(x,(1/y[1],1/y[0]))
def pad(x,e):return x[0]-e,x[1]+e
def mag(x):return max(map(abs,x))
def pr(x,n=10):
 b=10**n;return [float(Q((x[0]*b)//1,b)),float(Q(-(-x[1]*b//1),b))]
def grow(x):return pad(x,Q('1e-16')*mag(x))
V={}
for line in Path('native48_orbit_shell_odd2_radial.jsonl').read_text().splitlines():
 q=json.loads(line,parse_float=Q);mask=q['mask']
 P=tuple(grow(tuple(i)) for i in q['raw'])
 p0=P[0]
 j=[dv(P[i],p0) for i in (1,2,3)]
 ev=(eps[3],2*eps[2],2*eps[5])
 j=[pad(x,y+eps[0]*mag(x)) for x,y in zip(j,ev)]
 V[mask]=dict(k=j[0],ss=j[1],mixed=mi(j[2],mu(j[0],j[1])),base=pad(p0,eps[0]/(1-eps[0])*mag(p0)))
cross={k:pl(mi(mi(V[3][k],V[1][k]),V[2][k]),V[0][k]) for k in ('k','ss','mixed')}
assert cross['mixed'][0]>0
def Fg(w):
 N=30;x=Q(1);A=x;B=C=D=Q()
 for n in range(1,N+1):
  y=x/(4*n*(n+1));x=y*w;A+=x;B+=n*y;C+=2*n*x;D+=2*n*n*y
 c=Q(16**(N+1),factorial(N+1)*factorial(N+2));assert c*4*(N+1)**2<Q('1e-16')
 return tuple((z,z+Q('1e-16')) for z in (A,B,C,D))
rest_k=(Q(D['rest_exp_constant_K']),)*2
rest_s=rest_m=(Q(D['rest_exp_constant_hessian']),)*2
for g,n in D['frozen_other_even_field_group'].items():
 h,hg,hk,hgk=Fg(int(g))
 z=dv(hg,h);k=dv(hk,h);d=mi(dv(hgk,h),mu(z,k))
 m=(Q(D['frozen_other_gss_spill'][g]),)*2
 rest_k=pl(rest_k,mu((Q(n),)*2,k))
 rest_s=pl(rest_s,mu(m,z));rest_m=pl(rest_m,mu(m,d))
S=dict(k=rest_k,ss=rest_s,mixed=rest_m)
R={}
for b,Z in V.items():
 t={k:pl(v,S[k]) for k,v in Z.items() if k in S}
 c=((Q(1),)*2,(Q(),)*2,mu(t['ss'],(Q(1,2),)*2),t['k'],(Q(),)*2,mu(pl(t['mixed'],mu(t['ss'],t['k'])),(Q(1,2),)*2))
 R[b]=dict(total_log={k:pr(v) for k,v in t.items()},six_normalized=[pr(x) for x in c],local_log={k:pr(v) for k,v in Z.items() if k in S})
print(json.dumps(dict(all_1504_C1_Haar=True,all_literal_79_marks=True,masks={'0':'both pinned','1':'first V odd free','2':'second V odd free','3':'both V odd free'},
 no_artificial_weights=True,local_partition_relative_taylor_pads=list(map(float,eps)),
 same_input_2_odd_release_interaction={k:pr(v) for k,v in cross.items()},
 total_fixture_moments=R,not_full_T_B=True),indent=2))
