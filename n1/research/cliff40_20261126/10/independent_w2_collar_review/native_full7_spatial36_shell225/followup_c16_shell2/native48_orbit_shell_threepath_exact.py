from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import csv
import json
D=json.load(open('native48_orbit_shell_threepath.json'))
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
for t in range(18):u=m(u,r);v=m(v,rp)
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
for q in csv.reader(open('native48_orbit_shell_threepath_raw.csv')):
 mask=int(q[0]);rows=list(map(Q,q[1:]))
 p,k,s,sk=[grow(rows[i:i+2]) for i in range(0,8,2)]
 B=[dv(x,p) for x in (k,s,sk)];ev=(eps[3],2*eps[2],2*eps[5]);k,s,sk=[pad(x,e+eps[0]*mag(x)) for x,e in zip(B,ev)]
 V[mask]=dict(k=k,ss=s,mixed=mi(sk,mu(k,s)))
# Center-only exactly has no source response change: all its own bucket/links are mark-free and all marked leaves pinned.
X={k:mi(V[7][k],V[3][k]) for k in V[7]}
strict={k:pl(mi(mi(V[7][k],V[3][k]),V[4][k]),V[0][k]) for k in V[7]}
strict['ss']=X['ss'];strict['mixed']=X['mixed']
assert X['mixed'][1]<0
b=json.load(open('native48_orbit_shell_fourcolor_ext_exact.json'),parse_float=Q)
plus={k:pl(x,tuple(b['partial_total_log'][k])) for k,x in X.items()}
print(json.dumps(dict(added_to_actual_224=True,all_lit_79=True,core_225_variables=True,
 triple_center=D['selected']['center'],leaves=D['selected']['leaves'],literal_responsive_marks=D['selected']['source_count'],
 actual_local_log_by_mask={m:{k:pr(x) for k,x in v.items()} for m,v in V.items()},
 incremental_due_to_center_release_after_two_released_leaves={k:pr(x) for k,x in X.items()},
 connected_correction_vs_center_only={k:pr(x) for k,x in strict.items()},
 enlarged_225_pinned_outer_model={k:pr(x) for k,x in plus.items()},exact_per_product_pads=list(map(float,eps)),
 no_implied_full_orbit_sign=True),indent=2))
