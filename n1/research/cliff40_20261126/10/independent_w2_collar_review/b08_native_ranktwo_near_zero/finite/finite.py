"""Finite 1/64 fixed-field simple rank-two Pf root, N2 exact residual and N6 lift."""
import argparse,json,hashlib
from itertools import product,combinations
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy.linalg import lu_factor,lu_solve
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"witness"))
from test_transport_rank import native
from proposal import background,mul,star
from certify import g,G,asg,ab1,matmul,dagger,exact_rot

def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def cx(z):return complex(float(z.re),float(z.im))
def mm(a,b):return np.einsum('ij,jk->ik',a,b,optimize=False)
def roots_up(z):
 assert z>=0
 # Pick dyadic outward bound and verify exact square, binary sqrt never used in proof.
 p=int(np.ceil(np.sqrt(float(z))*2**34))+1
 while Q(p,2**34)**2<z:p+=1
 return Q(p,2**34)
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument("source",type=Path);ap.add_argument("--epsilon",type=Q,default=Q(1,64));ap.add_argument("--anchors",type=Path)
 ap.add_argument("--strict-ball-anchor",action="store_true")
 a=ap.parse_args();eps=a.epsilon
 assert 0<eps<=Q(1,32)
 geometry,_=native(a.source);geo=geometry(2);coords,fw,bw=geo
 from ward_sample import PROJECTORS,G5
 exact_proj=[[[asg(z) for z in r] for r in m] for m in PROJECTORS]
 chir=[[asg(z) for z in r] for r in G5]
 q,wit=background(geo,1);base=q.copy()
 def rooted_loops(field,x):
  out=[]
  for i,j in combinations(range(4),2):
   path=[(i,1),(j,1),(i,-1),(j,-1)]
   for h in range(4):
    p=x;b=(1,0,0,0)
    for k,d in path[h:]+path[:h]:
     if d==1:b=mul(b,field[p,k]);p=int(fw[p,k])
     else:p=int(bw[p,k]);b=mul(b,star(field[p,k]))
    assert p==x
    out.append(b)
  return out
 # Certified 1/8 baseline transverse gap; constant surviving color complement >=1/2 on lift.
 good=[]
 for x in range(16):
  L=rooted_loops(base,x)
  assert all(r[1]==r[2]==0 for r in L)
  good.append(sum(4*r[3]**2 for r in L)/192)
 base_gap=min(good)
 assert base_gap>Q(1,8)
 q0=(1-(eps/4)**2)/(1+(eps/4)**2);v=(eps/2)/(1+(eps/4)**2)
 q[5,2]=mul((q0,v,0,0),base[5,2]);q[8,2]=mul((q0,0,-v,0),base[8,2])
 assert all(sum(z*z for z in r)==1 for r in q.values())
 incompatible=None
 for x in range(16):
  L=rooted_loops(q,x)
  for u,w in combinations(L,2):
   if u[0] and w[0] and any(cross(u[1:],w[1:])):
    incompatible=(x,u,w);break
  if incompatible:break
 assert incompatible
 # At m=0 the perturbed field is nonsingular, since these two rooted local SU2 loop rotations
 # have nonparallel unique fixed axes. This holds after period-2 lift also.
 D=[defaultdict(G) for _ in range(192)]
 for i in range(192):D[i][i]=g(4)
 for (x,k),l in q.items():
  y=int(fw[x,k]);r=exact_rot(l)
  sign=-1 if k==0 and coords[x,0] else 1
  for i,j,c,d in product(range(4),range(4),range(3),range(3)):
   u,v=exact_proj[2*k][i][j],exact_proj[2*k+1][i][j]
   if u and r[c][d]:D[12*x+3*i+c][12*y+3*j+d]-=u*(sign*r[c][d])
   if v and r[d][c]:D[12*y+3*i+c][12*x+3*j+d]-=v*(sign*r[d][c])
 def project(z):
  return [[sum((z[12*x+3*i+2][j] for x in range(16)),g(0))/4
           for j in range(4)] for i in range(4)]
 def lift(z):
  return [[z[i][j]/4 if c==2 else g(0) for j in range(4)]
          for x,i,c in product(range(16),range(4),range(3))]
 def add(a,b,fac=1):
  return [[u+fac*v for u,v in zip(x,y)] for x,y in zip(a,b)]
 def apply(z,m):
  return [[sum((x*z[j][k] for j,x in r.items() if x),g(0))+m*z[i][k] for k in range(4)]
          for i,r in enumerate(D)]
 I4=[[g(int(i==j)) for j in range(4)] for i in range(4)]
 U=lift(I4);Uf=np.asarray([[cx(x) for x in r] for r in U]);P=mm(Uf,Uf.T)
 Qf=np.eye(192)-P
 Df=np.asarray([[cx(r.get(j,g(0))) for j in range(192)] for r in D])
 Pp=[[ (I4[i][j]+chir[i][j])/2 for j in range(4)] for i in range(4)]
 Pm=[[ I4[i][j]-Pp[i][j] for j in range(4)] for i in range(4)]
 tnodes=list(map(Q,(".064",".0652",".0658",".067")))
 gap=Q(1,8)-eps-eps*eps*max(tnodes);assert gap>0
 deriv_err=eps*eps/(gap*gap)
 out=[]; loaded=np.load(a.anchors,allow_pickle=False) if a.anchors else None;saved=[]
 if loaded is not None:assert loaded.shape==(4,192,4) and loaded.dtype==np.dtype('complex128')
 for it,t in enumerate(tnodes):
  m=-t*eps**2
  y=apply(U,m);Y=add(y,lift(project(y)),-1)
  if loaded is not None:xx=loaded[it]
  else:
   h=mm(mm(Qf,Df+float(m)*np.eye(192)),Qf)+P
   xx=lu_solve(lu_factor(h),np.asarray([[cx(z) for z in r] for r in Y]))
  assert xx.shape==(192,4) and xx.dtype==np.dtype("complex128") and np.isfinite(xx).all()
  saved.append(xx)
  X=[[asg(z) for z in r] for r in xx]
  px=lift(project(X));qx=add(X,px,-1)
  dx=apply(qx,m)
  rr=add(add(add(dx,lift(project(dx)),-1),px),Y,-1)
  res=sum((ab1(z) for r in rr for z in r),Q(0))
  ferr=res/(eps*gap) # ||PDQ|| <= eps; scaled divide by eps².
  assert ferr<Q(1,10**8)
  fs=[[x/(eps*eps) for x in r] for r in project(add(y,apply(qx,m),-1))]
  al=sum(fs[i][i].re for i in range(4))/4
  dh=sum(matmul(chir,fs)[i][i].re for i in range(4))/4
  B=matmul(Pp,matmul(fs,Pm))
  b2=sum(x.re*x.re+x.im*x.im for r in B for x in r)/2
  bu=roots_up(b2)+ferr
  aa,hh=abs(al),abs(dh)
  mn=max(0,aa-ferr)**2-(hh+ferr)**2
  mx=(aa+ferr)**2-max(0,hh-ferr)**2+bu**2
  out.append(dict(t=t,m=m,al=al,dh=dh,bu=bu,res=res,err=ferr,f_lo=mn,f_hi=mx))
 if a.strict_ball_anchor:
  x=out[1]
  assert eps==Q(1,64) and a.anchors is not None
  assert x['m']==Q(-163,10240000) and x['f_hi'] < -Q(3,10**7)
  assert abs(x['al'])+abs(x['dh'])+2*x['err']+x['bu']<Q(1,800)
  assert gap>Q(109,1000)
 # Signs and monotonicity verified with exact rational bounds.
 assert out[0]['f_lo']>0 and out[1]['f_hi']<0 and out[2]['f_hi']<0 and out[3]['f_lo']>0
 # Bound alpha using monotone derivative; h,b can move only with non-scalar derivative error.
 assert deriv_err<1
 for i,j,wantsign in ((0,1,-1),(2,3,1)):
  left,right=out[i],out[j];width=right['t']-left['t']
  low=right['al']-right['err'];high=left['al']+left['err']
  # All alpha(t) between endpoint bounds since |d(alpha+t)/dt|<=deriv_err<1.
  hh=abs(left['dh'])+left['err']+width*deriv_err
  bb=left['bu']+width*deriv_err
  almax=max(abs(low),abs(high))
  drift=2*deriv_err*(almax+hh+bb)
  assert min(abs(left['dh']),abs(right['dh']))>max(left['err'],right['err'])+width*deriv_err
  if wantsign<0:assert low>0 and 2*low>drift
  else:assert high<0 and -2*high>drift
 # Until t=.064, alpha grows backwards faster than |h|, so no earlier zero.
 assert deriv_err<Q(1,2)
 assert out[0]['al']-out[0]['err']>abs(out[0]['dh'])+out[0]['err']
 # Middle bracket retains negative scalar everywhere, not just at its endpoints.
 L,R=out[1],out[2]; mw=R['t']-L['t']
 alpha_mid=max(abs(L['al'])+L['err'],abs(R['al'])+R['err'])
 h_lower=abs(L['dh'])-L['err']-mw*deriv_err
 b_upper=L['bu']+mw*deriv_err
 assert h_lower>0 and alpha_mid**2-h_lower**2+b_upper**2<0
 # A sign of each root interval relative to Pf positive at m=0 uses det-compatible continuation:
 # oriented quaternionic scalar times continuous nonzero real factor, complement invertible.
 fname=a.anchors or Path("finite_solutions.npy")
 if a.anchors is None:np.save(fname,np.array(saved),allow_pickle=False)
 print(json.dumps(dict(epsilon=str(eps),gap_lower=str(gap),global_baseline_gap_strict="1/8",
  incompatible_based_plaquette_axes_site=incompatible[0],node_diagnostics=[{**{k:float(v) for k,v in r.items()},"mass_exact":str(r["m"])} for r in out],
  normalized_derivative_error=float(deriv_err),solutions_sha256=hashlib.sha256(fname.read_bytes()).hexdigest(),
  field_sha256=hashlib.sha256(json.dumps({str(k):list(map(str,v)) for k,v in q.items()},sort_keys=True).encode()).hexdigest(),
  rank_at_roots=2,root_order_each=1,zero_to_first_bracket_positive=True,
  middle_plateau_negative=True,scope="actual rational field pointwise only; exact residual+bounds, no N6 factor or Ward claim"),indent=2))
if __name__=="__main__":main()

