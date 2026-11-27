from fractions import Fraction as Q
from collections import defaultdict
from functools import cache
from math import factorial,comb
from native48_rational_gram_api import plus,times,neg,box,div
from native48_polymer import nb,edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R
import json
N=32
F=[factorial(n) for n in range(N+3)]
def atan(v):
 s=sum((-1)**i*v**(2*i+1)/(2*i+1) for i in range(30))
 return s,s+v**61/61
PI=plus(times((16,16),atan(Q(1,5))),neg(times((4,4),atan(Q(1,239)))))
@cache
def half(j):
 if not j:return (Q(1,2),Q(1,2))
 if j==1:return div((Q(2,3),Q(2,3)),PI)
 return times((Q(j-1,j+2),)*2,half(j-2))
def integrate(p,side):
 a=(Q(0),Q(0))
 for j,v in p.items():
  a=plus(a,times((v*side**j,)*2,half(j)))
 return a
def add(P,R,n=0,s=1):
 for j,v in R.items():P[j+n]+=s*v
 return P
@cache
def moment(l,i):
 M=defaultdict(Q)
 if (l+i)%2:return M
 n=(l+i)//2
 for t in range(l%2,min(l,i)+1,2):
  u=(l-t)//2;v=(i-t)//2
  M[t]+=Q(F[l]*F[i],2**(n+u+v)*F[n+1]*F[u]*F[v]*F[t])
 return M
def qss(H):
 out=defaultdict(Q)
 for j,h in H.items():
  out[j]-=(Q(j)+Q(j*(j-1),3))*h
  if j>=2:out[j-2]+=Q(j*(j-1),3)*h
 return out
def terms(sign):
 H=[defaultdict(Q) for j in range(N+1)]
 for j in range(N//2+1):
  for i in range(N-2*j+1):
   for l in range(i%2,j+1,2):
    w=Q(comb(j,l)*2**(j-l)*(2*sign)**l,4**j*F[j]*F[j+1]*F[i])
    add(H[2*j+i],moment(l,i),s=w)
 M=[defaultdict(Q) for _ in H]; C=[defaultdict(Q) for _ in H]
 for j,h in enumerate(H):
  q=qss(h)
  for i in range(N-j+1):
   add(M[j+i],h,i,Q(1,F[i]))
   add(C[j+i],q,i,Q(1,F[i]))
 return M,C
def tail(a,j):
 n=N+1
 first=Q(4**(n-a),F[n-a])*n**j
 ratio=Q(4,n+1-a)*Q(n+1,n)**j
 return first/(1-ratio)
def sc(q,s):return times(q,(s,s))
def export(sign):
 M,C=terms(sign)
 bins=[]
 for side in (-1,1):
  row={}
  for name,P,der,jet in [('M',M,0,0),('Mk',M,1,0),('Q',C,0,2),('Qk',C,1,2)]:
   poly=defaultdict(Q)
   for j,p in enumerate(P):add(poly,p,s=j if der else 1)
   rad=tail(0,der) if not jet else tail(1,der)+tail(2,der)
   row[name]=plus(integrate(poly,side),box(0,rad/2))
  bins.append(row)
 full={a:plus(bins[0][a],bins[1][a]) for a in bins[0]}
 norm=[dict(mass=div(b['M'],full['M']),mass_dk=div(plus(b['Mk'],neg(times(b['M'],div(full['Mk'],full['M'])))),full['M']),
      directional_num=b['Q'],mixed_num=b['Qk']) for b in bins]
 for b,z in zip(bins,norm):
  z['bin_hessian']=div(b['Q'],b['M'])
  z['bin_flow']=div(plus(b['Qk'],neg(times(z['bin_hessian'],b['Mk']))),b['M'])
 w=(Q(0),Q(0)); a=(Q(0),Q(0))
 for z in norm:
  w=plus(w,times(z['mass'],z['bin_flow']))
  a=plus(a,times(z['mass_dk'],z['bin_hessian']))
 f=div(full['Q'],full['M'])
 flow=div(plus(full['Qk'],neg(times(f,full['Mk']))),full['M'])
 assert div(full['M'],full['M'])[0]>0
 return dict(boxes=bins,normalized=norm,flow=flow,hessian=f,within_bin_flow=w,between_bin_flow=a)
x=(4,5,5,3);y=nb(x,1,1);V={x,y,nb(x,0,1),nb(y,0,1)}
E={edge(p,q)[0] for p in V for q in neighbors(p) if q in V}
marked=x+(1,)
assert len(E)==4 and set(R[0])&E=={marked} and R[0][marked]==-1
assert {e for e in E if qsign(e[:4],e[4],0,1)<0}=={marked}
a,b=export(-1),export(1)
assert a['flow'][0]>0>b['flow'][1]
def fmt(x):
 if type(x)==tuple:return [str(q) for q in x]
 if type(x)==list:return [fmt(q) for q in x]
 if type(x)==dict:return {k:fmt(q) for k,q in x.items()}
 return x
print(json.dumps(fmt(dict(edges=sorted(E),marked=marked,degree=N,native_frustrated=a,edge_toggled_control=b)),indent=2))
