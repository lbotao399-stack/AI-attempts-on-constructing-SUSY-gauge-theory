"""Finite original N6 exact two-link source contraction; no native factor or sample."""
import sys,json
from pathlib import Path
from hashlib import sha256
from itertools import product,combinations
from functools import lru_cache
from math import isqrt
import sympy as s
sys.set_int_max_str_digits(30000)
p=Path('/tmp/ward-n6-link-field.5wJ85M/check.py')
assert sha256(p.read_bytes()).hexdigest()=='1430cb2dbf882352eac6335a3c555b51a492ce0a35acbebc46aa0d2f83e1d814'
sys.path.append(str(p.parent))
from check import G,C,ad,signed_block
from one_link_conditional_gate import step
NATIVE=Path('/tmp/susy-near-zero-archive.FvCEaK')
PINS={'ward_sample':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d',
      'wilson_gauge':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'}
for k,h in PINS.items():assert sha256((NATIVE/(k+'.py')).read_bytes()).hexdigest()==h
Q=s.QQ.algebraic_field(s.sqrt(3));cv=lambda a:Q.from_sympy(s.sympify(a))
q=s.Rational
one=(q(1),q(0),q(0),q(0))
roots=[(cv(s.cos(j*s.pi/6)),cv(s.sin(j*s.pi/6))) for j in range(12)]
coords=list(product(range(6),repeat=4))
planes=tuple(combinations(range(4),2)); bivec=[G[i]*G[j] for i,j in planes]
def mul(a,b):
 l,x,y,z=a;r,u,v,w=b
 return (l*r-x*u-y*v-z*w,l*u+x*r+y*w-z*v,l*v-x*w+y*r+z*u,l*w+x*v-y*u+z*r)
def star(a):l,*v=a;return l,*(-x for x in v)
def geometry(a):
 cf={}
 for x in coords:
  for i,j in planes:
   paths=((i,1),(j,1),(i,-1),(j,-1))
   sr=[q(0)]*3
   for h in range(4):
    y=x;k=one
    for mu,d in paths[h:]+paths[:h]:
     a0=y if d>0 else step(y,mu,-1)
     t=a.get((a0,mu),one)
     if t!=one:k=mul(k,t if d>0 else star(t))
     y=step(y,mu,d)
    for j0,z in enumerate(k[1:]):sr[j0]+=z/2
   if any(sr):cf[x,(i,j)]=sr
 return cf
def make_green(m):
 sym=[]
 for p in product(range(1,12,2),range(0,12,2),range(0,12,2),range(0,12,2)):
  c=[roots[a][0] for a in p];si=[roots[a][1] for a in p]
  d=cv(4+m)-sum(c,Q.zero);e=d*d+sum((y*y for y in si),Q.zero)
  sym.append((p,d/e,[z/e for z in si]))
 @lru_cache(None)
 def spin(dis):
  v=[Q.zero]*5
  for p,a,b in sym:
   c,t=roots[sum(x*y for x,y in zip(p,dis))%12]
   v[0]+=a*c
   for j,x in enumerate(b):v[j+1]+=x*t
  r=[s.simplify(Q.to_sympy(x/Q(6**4))) for x in v]
  assert all(x.is_Rational for x in r)
  return r[0]*s.eye(4)+sum((r[j+1]*G[j] for j in range(4)),s.zeros(4))
 def site(x,y):return s.kronecker_product(spin(tuple(a-b for a,b in zip(x,y))),s.eye(3))
 return site
def block(g,X,Y):return s.BlockMatrix([[g(x,y) for y in Y] for x in X]).as_explicit()
def rational_sqrt(x):
 n,d=map(int,s.fraction(x)); a,b=isqrt(n),isqrt(d);assert a*a==n and b*b==d
 return q(a,b)
def source_site(cf,o,inds):
 return [sum((cf.get((o,ij),(0,0,0))[j]*bivec[k] for k,ij in enumerate(planes) if k in inds),s.zeros(4)) for j in range(3)]
def main(m=q(0)):
 x0,x1=coords[0],(1,0,0,0);mu=1
 choices=((q(3,5),0,0,q(4,5)),(q(3,5),q(16,25),0,q(12,25)))
 assert all(sum(u*u for u in a)==1 for a in choices)
 links={(x0,mu):choices[0],(x1,mu):choices[1]}
 f=geometry(links); cfg=make_green(m)
 J=(x0,step(x0,mu,1),x1,step(x1,mu,1))
 u,k,_=signed_block(mu,ad(choices[0])-s.eye(3),1)
 u2,k2,_=signed_block(mu,ad(choices[1])-s.eye(3),1)
 U=s.diag(u,u2);K=s.diag(k,k2)
 cc=s.diag(*(s.kronecker_product(C,s.eye(3)) for _ in J))
 # ΔD=cc^-1 U K U^T. No inverse K.
 V=cc.inv()*U
 Z=U.T*block(cfg,J,J)*V
 assert Z==-Z.T
 H=s.eye(24)+K*Z
 det=s.simplify(H.det(method='domain-ge')); P=rational_sqrt(det)
 assert P>0
 hv=H.inv(method='DM')*K
 origins=(0,21,111,126)
 result={}
 @lru_cache(None)
 def propagator(y,o):
  return s.simplify(cfg(y,o)-block(cfg,[y],J)*V*hv*U.T*block(cfg,J,[o]))
 def coeff(y,channel,i):
  if channel==1:return sum((f.get((y,planes[k]),(0,0,0))[i]*G[k+1] for k in range(3)),s.zeros(4))
  M=sum((f.get((y,ij),(0,0,0))[i]*bivec[k] for k,ij in enumerate(planes)),s.zeros(4))
  return M if channel==0 else M*G[0]
 Ys=sorted({y for y,ij in f if y[0] in (1,2,3)})
 for o in origins:
  loc=coords[o];result[o]={}
  for name,inds in (('electric',range(3)),('magnetic',range(3,6)),('full',range(6))):
   src=source_site(f,loc,inds)
   out=[]
   for ch in range(3):
    corr=s.zeros(4)
    for y in Ys:
     wt=(q(1) if y[0]==2 else q(0)) if ch==0 else q(1,2) if y[0]==3 else -q(1,2) if y[0]==1 else q(0)
     if not wt:continue
     for i,j in product(range(3),repeat=2):
      a,b=coeff(y,ch,i),src[j]
      if a.is_zero_matrix or b.is_zero_matrix:continue
      R=propagator(y,loc)
      mat=R.extract([3*l+i for l in range(4)],[3*l+j for l in range(4)])
      corr-=wt*a*mat*b
    out.extend([s.simplify(s.trace(corr)),s.simplify(s.trace(G[0]*corr))])
   assert all(v.is_Rational for v in out)
   result[o][name]=out
 # Independent contraction cross-check against frozen original numpy native source and loops.
 import numpy as np
 sys.path.insert(0,str(NATIVE))
 import wilson_gauge,ward_sample
 for name in PINS:assert Path(sys.modules[name].__file__).resolve()==(NATIVE/(name+'.py')).resolve()
 geo=wilson_gauge.geometry(6)
 raw_links=np.zeros((1296,4,4));raw_links[:,:,0]=1
 for (x,d),z in links.items():raw_links[coords.index(x),d]=list(map(float,z))
 ff,_=wilson_gauge.curvature(raw_links,geo)
 f0=np.zeros_like(ff)
 for (y,ij),z in f.items():f0[coords.index(y),planes.index(ij)]=list(map(float,z))
 assert np.max(abs(ff-f0))<1e-14
 p1=np.zeros((1296,4,3,12),complex)
 for y in Ys:p1[coords.index(y)]=np.asarray(propagator(y,coords[0])).astype(complex).reshape(4,3,12)
 native=ward_sample.projections(ff,p1,geo,origin=0)
 native_err=max(abs(np.asarray([list(map(float,result[0][d])) for d in ('electric','magnetic','full')])-native.reshape(3,6)).ravel())
 assert native_err<1e-14
 stats={}
 for d in ('electric','magnetic','full'):
  a=[P*sum(result[o][d][i] for o in origins)/4 for i in range(6)]
  c0,c1,T0,T1,S0,S1=a; D=c0*T1-c1*T0; B=S1*T0-S0*T1
  if d in ('electric','full'):
   assert [int(s.sign(v)) for v in a]==[-1,1,-1,1,-1,-1] and D>q(33,10**7) and B>q(11,10**7)
  else:assert all(v==0 for v in a)
  stats[d]=dict(raw_over_Pf_free=list(map(str,a)),raw_approx=list(map(float,a)),D_over_Pf_free_sq=str(D),B_over_Pf_free_sq=str(B),
   D_approx=float(D),B_approx=float(B))
 print(json.dumps(dict(mass=str(m),fixture='original N6 only two adjacent spatial links',nonidentity_links={str(k):list(map(str,v)) for k,v in links.items()},
   actual_origins=origins,per_origin_sign={o:{d:[int(s.sign(v)) for v in a] for d,a in v.items()} for o,v in result.items()},
   all_nontrivial_clover_sites=len(set(y for y,k in f)),compressed_update_rank=24,native_projection_crosscheck_max=float(native_err),positive_Pf_ratio=str(P),stats=stats),indent=2))
if __name__=='__main__':main(q(sys.argv[1]) if len(sys.argv)>1 else q(0))
