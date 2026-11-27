from fractions import Fraction as F
from math import factorial,comb
from pathlib import Path
import json
p=json.loads(Path('native48_ladder_near_rank.json').read_text())
Q=F
unit=(Q(1),Q(),Q(),Q(),Q(),Q())
zero=(Q(),)*6
# Basis 1,s,s²,t,s*t,s²*t (k=1+t), coefficients of Taylor not derivatives.
def mult(A,B):
 z=[Q()]*6
 for a,x in enumerate(A):
  for b,y in enumerate(B):
   if a//3+b//3<2 and a%3+b%3<3:z[3*(a//3+b//3)+a%3+b%3]+=x*y
 return tuple(z)
def add(A,B):return tuple(x+y for x,y in zip(A,B))
def scl(A,x):return tuple(t*x for t in A)
def sm(T):
 z=zero
 for x in T:z=add(z,x)
 return z
def r(q,m):
 j=(-q[1],q[0],-q[3],q[2])
 return tuple((q[x],m*j[x],-Q(m*m,2)*q[x],Q(),Q(),Q()) for x in range(4))
def dot(a,b):return sm(mult(x,y) for x,y in zip(a,b))
def rp(A,d):
 p=[unit]
 for _ in range(d):p.append(mult(p[-1],A))
 return p
N0=36
F0=[Q(1,4**n*factorial(n)*factorial(n+1)) for n in range(N0+1)]
K=[(1,0,0,2*j,0,0) for j in range(N0+1)]
e0=(Q(1),Q(),Q(),Q())
def calc(f,q,z,N):
 a,ab=f['alpha'],f['beta'];l,m=x,e=f['effective_angles']
 H=[scl(x,ab) for x in r(z,m)]
 for v,sg,k in f['raw_frozen_links']:
  H=[add(x,scl(y,sg)) for x,y in zip(H,r(e0,k))]
 A=add(unit,dot(H,H));D=scl(dot(r(q,l),H),2*a)
 Adeg=rp(A,N0);Ddeg=rp(D,N)
 shift=[]
 for i in range(N+1):
  C=sm(scl(mult(Adeg[j-i],K[j]),F0[j]*comb(j,i)) for j in range(i,N0+1))
  shift.append(mult(C,Ddeg[i]))
 GA=rp(add(A,D),N0)
 truth=sm(scl(mult(GA[j],K[j]),F0[j]) for j in range(N0+1))
 return truth,shift
J=((Q(3,5),Q(4,5),Q(),Q()),(Q(5,13),Q(),Q(12,13),Q()),(Q(),Q(3,5),Q(),Q(4,5)),e0)
cases=[(J[0],J[1]),(J[1],J[2]),(J[2],J[3]),(J[3],J[0])]
worst={(a,b):Q() for a in (0,1) for b in range(6)}
out=[]
for rec in p['verified_native_horizontal_cut_factors']:
 rail=rec['rail']; deg=17 if rail==0 else 16
 for u,v in cases:
  h,t=zip(*(calc(r,u,v,deg) for r in rec['stars']))
  truth=mult(h[0],h[1])
  appr=sm(mult(a,b) for i,a in enumerate(t[0]) for j,b in enumerate(t[1]) if i+j<=deg)
  vals=[(abs(a-b)+Q('1e-20'))/truth[0]*(2 if i%3==2 else 1) for i,(a,b) in enumerate(zip(truth,appr))]
  for i,a in enumerate(vals):worst[rail,i]=max(worst[rail,i],a)
  assert max(vals)<Q('3.905e-7' if rail==0 else '1.572e-9')
  out.append((rail,rec['link'],[float(v) for v in vals]))
assert worst[0,1]>Q('1e-20') and worst[1,1]<Q('1e-19')
print(json.dumps(dict(exact_rational_control_cases=len(out),max_relative_errors={str(k):float(v) for k,v in worst.items()},true_native_records_checked=True),indent=2))
