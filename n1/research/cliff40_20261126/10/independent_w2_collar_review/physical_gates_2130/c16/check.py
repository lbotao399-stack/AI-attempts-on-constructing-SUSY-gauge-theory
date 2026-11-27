from pathlib import Path
from itertools import product
from functools import lru_cache
from fractions import Fraction as F
from math import factorial,comb
import json,hashlib,sys
import re
P="db5565470528fe6defde88f80becd360963e6d52da56d518d352298626c94da8"
G="b2d254a2debe99f842e8e37273095867ffa52e17d458562aff1c5ee2643e9af2"
def pin(path,h):
 b=Path(path).read_bytes()
 if hashlib.sha256(b).hexdigest()!=h:raise ValueError("wrong scoped proof input")
 return json.loads(b)
def pt(a):return a,a
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 v=[x*y for x,y in product(a,b)];return min(v),max(v)
def div(a,b):
 if b[0]<=0:raise ValueError("bad denominator")
 return mul(a,(1/b[1],1/b[0]))
def sc(a,x):return mul(a,pt(F(x)))
@lru_cache(None)
def hmoment(j):
 if j%2:return F(0)
 k=j//2
 return F(comb(2*k,k),(k+1)*4**k)
def build():
 q=pin(sys.argv[1],P)
 m=re.fullmatch(r"(\d+)\*u\*\*2/(\d+) \+ (\d+)\*u/(\d+) \+ (\d+)/(\d+)", q["ratio_polynomial"])
 if m is None: raise ValueError("unexpected frozen quadratic format")
 n2,d2,n1,d1,n0,d0=map(int,m.groups())
 co=[F(n0,d0),F(n1,d1),F(n2,d2)]
 assert all(x>0 for x in co) and sum(co)==1
 g=F(pin(sys.argv[2],G)["q_all_center_plus_derivative_per_penalty"])
 assert g<0
 @lru_cache(None)
 def unnorm(k,x):
  n=72; e=F(1); a=F(0)
  for j in range(n+1):
   a+=e*sum(v*hmoment(k+j+2*i) for i,v in enumerate(co))
   e*=x/(j+1)
  return a,a+e/(1-x/(n+2))
 def derivative(l,h,f,response=None):
  # Coarse p=1; fine a=±6 staples. Total x=(1+a)β.
  if f==0:raise ValueError()
  slope=f if response is None else response
  a,b=sorted([abs(f)*l,abs(f)*h])
  I=[(unnorm(k,a)[0],unnorm(k,b)[1]) for k in range(4)]
  mm=[div(I[k],I[0]) for k in (1,2,3)]
  m1,m2,m3=mm
  if f<0:m1,m3=neg(m1),neg(m3)
  v=sub(m2,mul(m1,m1)); zz=sc(sub(pt(F(1)),m2),F(1,3)); cov=sc(sub(mul(m1,m2),m3),F(1,3))
  beta=(l,h)
  out=add(m1,sc(mul(beta,v),slope))
  out=sub(out,sc(mul(beta,zz),2))
  out=sub(out,sc(mul(mul(beta,beta),cov),slope))
  return sc(out,g) # C_E' = 8g c'(β)
 def mixture(l,h):
  rows={}
  for f in (7,-5):
   x,y=sorted((abs(f)*l,abs(f)*h))
   rows[f]=[(unnorm(k,x)[0],unnorm(k,y)[1]) if f>0 or k%2==0 else neg((unnorm(k,x)[0],unnorm(k,y)[1])) for k in range(4)]
  ab=[add(rows[7][k],rows[-5][k]) for k in range(3)]
  rates=[add(sc(rows[7][k+1],7),sc(rows[-5][k+1],-5)) for k in range(3)]
  mm=[div(ab[k],ab[0]) for k in range(3)]; logz=div(rates[0],ab[0])
  dm=[sub(div(rates[k],ab[0]),mul(mm[k],logz)) for k in range(3)]
  beta=l,h
  zz=sc(sub(pt(F(1)),mm[2]),F(1,3)); dz=sc(dm[2],-F(1,3))
  v=add(mm[1],mul(beta,dm[1]));v=sub(v,sc(mul(beta,zz),2));v=sub(v,mul(mul(beta,beta),dz))
  return sc(v,g)

 out=[]
 for slope in (7,-5):
  boxes=768
  I=[derivative(1+F(i,boxes),1+F(i+1,boxes),slope) for i in range(boxes)]
  l=min(i[0] for i in I);h=max(i[1] for i in I)
  v=derivative(F(1),F(1),slope); vv=derivative(F(1),F(1),slope,response=1)
  out.append(dict(incoming_total_exponent_rate=slope,boxes=boxes,range_on_beta_1_2=[float(l),float(h)],range_at_beta_1=[float(t) for t in v],
   frozen_fine_response_at_beta1=[float(t) for t in vv],rational_outer_beta_1_2=[str(F(l.numerator*10000//l.denominator,10000)),str(F(-((-h.numerator*10000)//h.denominator),10000))],positive_lower_rational=str(F(1,20)) if l>F(1,20) else None,strictly_negative=bool(h<0)))
 mix=[mixture(1+F(i,768),1+F(i+1,768)) for i in range(768)]
 ml=min(t[0] for t in mix); mh=max(t[1] for t in mix)
 at1=mixture(F(1),F(1))
 print(json.dumps(dict(equal_center_prior_mixture=dict(range_beta_1_2=[float(ml),float(mh)],strictly_negative=mh<0,
    derivative_at_beta1=[float(t) for t in at1],averaged_partition_before_log=True),pf_weight_pin=P,projector_pin=G,fine_staple_strengths=[6,-6],coarse_penalty=1,
   scope="one physical native fixed-neighbor fine link (+/- center-gauge fields), copied probe row shape only; NOT joint 324-link fine push",results=out,samples=False),sort_keys=True))
if __name__=="__main__":build()
