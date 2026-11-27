from fractions import Fraction as Q
from native48_rational_gram_api import compute
from native48_polymer import nb
from native48_nonflat import qsign
from native48_pilot import R
import json
A=[[7,0,0,0],[0]*4,[0]*4]
def B(s):return [[s,0,0,0],[0,s,0,0],[-s,0,0,0]]
def uncertainty(r):
 w,u,v=15,7,7
 dw,du,dv=14*r,7*r,7*r
 t=7*r  # tilt variation <= tanh(dw/2) <= dw/2
 def df(f,d):return d+2*f*t
 def dc(f,d,g,e):
  return df(f*g,f*e+g*d)+f*df(g,e)+g*df(f,d)
 var=dc(u,du,u,du)
 q=dc(u*u,2*u*du,w,dw)+2*df(u,du)*u*w
 return df(v,dv)+var,df(v,dv)+dc(v,dv,w,dw)+2*var+q
x=(4,5,5,3);d=1;y=nb(x,d,1)
def spokes(x,other):
 out={}
 for i in range(4):
  for s in (-1,1):
   v=nb(x,i,s)
   if v==other:continue
   out[v]=qsign(x if s==1 else v,i,0,1)
 return out
left,right=spokes(x,y),spokes(y,x)
assert len(left)==len(right)==7 and not (left.keys() & right.keys())
assert R[0][x+(d,)]==-1 and qsign(x,d,0,1)==-1
assert len(set(left)|set(right))==14
pair=[min(left),min(right)]
E={e for v in set(left)|set(right) for i in range(4) for e in [v+(i,),nb(v,i,-1)+(i,)]}
assert len(E)==106
for r in [Q(1,10000),Q(1,100000),Q(1,1000000)]:
 dss,dssk=uncertainty(r)
 p=compute(1,A,B(7),-1)
 m=compute(1,A,B(-7),-1)
 cb=lambda v,key,err:(v[key][0]-err,v[key][1]+err)
 vals={name:cb(q,key,err) for name,q,key,err in (
 ('aligned_ss',p,'Yss',dss),('anti_ss',m,'Yss',dss),('aligned_ssk',p,'Yssk',dssk),('anti_ssk',m,'Yssk',dssk))}
 if vals['aligned_ssk'][0]>0 and vals['anti_ssk'][1]<0:break
assert r==Q(1,1000000) or r==Q(1,100000) or r==Q(1,10000)
assert min(vals[n][0] for n in ('aligned_ss','aligned_ssk'))>0>max(vals[n][1] for n in ('anti_ss','anti_ssk'))
mass=Q(1,3**(2*len(E)))*(r**3/10)**12*(r**3/(4**3*10))**2
assert mass>Q(1,10**330)
def export(m):return [[list(k),m[k]] for k in sorted(m)]
print(json.dumps(dict(r=str(r),left_spokes=export(left),right_spokes=export(right),coupling_pair=pair,
 errors=list(map(str,(dss,dssk))),log_jet_boxes={k:[float(a) for a in v] for k,v in vals.items()},incident_edges=len(E),mass_strict_lower='1e-330',mass_exact_lower=str(mass),no_full_sign=True),indent=2))
