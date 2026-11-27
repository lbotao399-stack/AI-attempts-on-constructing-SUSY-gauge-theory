"""Finite 1/64 fixed-field simple rank-two Pf root, N2 exact residual and N6 lift."""
import argparse,json,hashlib
from itertools import product,combinations
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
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
 # Exact interpolation of cached augmented-complement solutions. No factors.
 from native_cofactor_bridge import projection_coefficients, LABELS
 assert eps==Q(1,64) and a.anchors is not None
 seed=Path(a.anchors)
 assert hashlib.sha256(seed.read_bytes()).hexdigest()=="486a08b3770e8baf5fa4c38406fff14f75c0f9aeb50b64979f754e8d41d6b645"
 saved=np.load(seed,allow_pickle=False)
 assert saved.shape==(4,192,4) and saved.dtype==np.dtype('complex128') and np.isfinite(saved).all()
 exact=[[[asg(z) for z in row] for row in sol] for sol in saved]
 tnodes=list(map(Q,(".064",".0652",".0658",".067")))
 gap=Q(1,8)-eps-eps*eps*max(tnodes)
 ep=eps*eps/(gap*gap)
 def at(t,j):
  u=(t-tnodes[j])/(tnodes[j+1]-tnodes[j]);assert 0<=u<=1
  m=-t*eps**2
  X=add([[z*(1-u) for z in r] for r in exact[j]],exact[j+1],u)
  y=apply(U,m); Y=add(y,lift(project(y)),-1)
  px=lift(project(X));qx=add(X,px,-1)
  dx=apply(qx,m)
  rr=add(add(add(dx,lift(project(dx)),-1),px),Y,-1)
  res=sum((ab1(z) for row in rr for z in row),Q(0))
  ferr=res/(eps*gap)
  fs=[[z/(eps*eps) for z in row] for row in project(add(y,apply(qx,m),-1))]
  al=sum(fs[i][i].re for i in range(4))/4
  hh=sum(matmul(chir,fs)[i][i].re for i in range(4))/4
  B=matmul(Pp,matmul(fs,Pm))
  b2=sum(z.re*z.re+z.im*z.im for row in B for z in row)/2
  gv=al*al-hh*hh+b2
  gr=2*ferr*(abs(al)+abs(hh)+roots_up(b2))+3*ferr**2
  L=add(U,qx,-1)
  S=[[ (2*al*I4[i][k]-fs[i][k]) for k in range(4)] for i in range(4)]
  return (gv-gr,gv+gr),L,S,res
 clover=[]
 for x in range(16):
  loops=rooted_loops(q,x)
  clover.append([[sum(loops[k+c][j] for c in range(4))/2 for j in (1,2,3)] for k in range(0,24,4)])
 # Cache actual pinned native contraction rows; no use of toy coefficient maps.
 orig=(0,3,5,6); coeff=[projection_coefficients(clover,list(map(int,coords[:,0])),x) for x in orig]
 def cofactor_marks(L,S):
  J=chir
  ls=matmul(L,matmul(S,J))
  CL=[]
  # Full Gamma5 acting on L: build transposed source maps at each physical site below.
  for x in range(16):
   for i,c in product(range(4),range(3)):
    CL.append([sum((J[i][k]*L[12*x+3*k+c][j] for k in range(4)),g(0)) for j in range(4)])
  joints=[matmul(ls,dagger(CL[12*o:12*o+12])) for o in orig]
  ans={}
  for label in LABELS:
   total=g(0);bound=Q(0)
   geom=Q(1,3) if label[1]=="chi" else Q(2,3)
   rows=[]
   for joint,C in zip(joints,coeff):
    # The native outer minus cancels the AP/relative-t lift minus.
    ss=Q(0); local=g(0)
    for j,z in enumerate(C[label]):
     for i,v in z:
      local+=v*joint[i][j]
      ss+=v.re*v.re+v.im*v.im
    bound+=roots_up(ss)
    rows.append((geom*local.re,geom*roots_up(ss),geom*local.im));total+=local
   ans[label]=(geom*total.re/4,geom*bound/4,geom*total.im/4,rows)
  return ans
 # Exact original N6 geometry: each source reduces to the indicated N2 origin,
 # each chi sink representative has 27 spatial copies, and derivative rows
 # have 54 copies (27 each at times 1 and 3, both abs weights 1/2).
 geo6=geometry(6);coords6=geo6[0];origin6=(0,21,111,126)
 assert tuple(sum(2**(3-k)*(int(u)%2) for k,u in enumerate(coords6[o])) for o in origin6)==orig
 for tc in (1,2,3):
  assert all(sum(tuple(r[1:]%2)==xyz and r[0]==tc for r in coords6)==27 for xyz in product(range(2),repeat=3))
 def normC(C,label):
  n=27 if label[1]=='chi' else 54
  return roots_up(n*sum(v.re*v.re+v.im*v.im for row in C[label] for _,v in row))
 def mulbox(a,b):
  v=[x*y for x,y in product(a,b)];return min(v),max(v)
 def subbox(a,b): return a[0]-b[1],a[1]-b[0]
 def outer(v,n):
  s=10**n
  return [str(Q((v[0]*s).__floor__(),s)),str(Q((v[1]*s).__ceil__(),s))]
 out=[]
 for j,x,y in [(0,Q(".064840020"),Q(".064840025")),(2,Q(".066119020"),Q(".066119025"))]:
  t=(x+y)/2;w=(y-x)/2
  fmid,L,S,res=at(t,j)
  # f is Pf of a four-component reduced block (equiv. quadratic alpha^2-h^2+b^2).
  # Obtain interval via matrix Frobenius deviation and same quadratic enclosure.
  ff=res/(eps*gap)+2*(1+ep)*w
  al=sum(S[i][i].re for i in range(4))/4
  # S=2 alpha I-F, so h_S=-h_F and b_S^2=b_F^2.
  hh=sum(matmul(chir,S)[i][i].re for i in range(4))/4
  Bk=matmul(Pp,matmul(S,Pm))
  b2=sum(z.re*z.re+z.im*z.im for row in Bk for z in row)/2
  v=al*al-hh*hh+b2
  e=2*ff*(abs(al)+abs(hh)+roots_up(b2))+3*ff**2
  Fcell=(v-e,v+e)
  fm=max(map(abs,Fcell))
  assert 1+eps/gap+res/gap<2
  lf=res/gap+2*eps**3*w/gap**2
  sf=3*ff
  mainerr=4*sf+4*lf*roots_up(sum(z.re*z.re+z.im*z.im for r in S for z in r))
  allm=cofactor_marks(L,S)
  marks={}
  for p in ("electric","magnetic","full"):
   per={o:{} for o in origin6}; avg={}
   for label in ((p,k,s) for k in ("chi","T","S") for s in (0,1)):
    name=label[1]+str(label[2]); rows=[]
    for o,C,(c,n,im) in zip(origin6,coeff,allm[label][3]):
     # 12 charge source columns, charge unitary; ||C^-1||_F on restricted sources <=sqrt(12)/g<4/g.
     err=n*mainerr+eps**2*fm*4*normC(C,label)/gap
     assert abs(im)<=err
     box=(c-err,c+err);rows.append(box);per[o][name]=outer(box,14)
    avg[name]=tuple(sum(row[k] for row in rows)/4 for k in (0,1))
   Dbox=subbox(mulbox(avg["chi0"],avg["T1"]),mulbox(avg["chi1"],avg["T0"]))
   B=subbox(mulbox(avg["S1"],avg["T0"]),mulbox(avg["S0"],avg["T1"]))
   marks[p]={"per_origin":per,"mean":{k:outer(b,14) for k,b in avg.items()},"D":outer(Dbox,17),"B":outer(B,17)}
  out.append(dict(t=list(map(str,(x,y))),mass=list(map(str,(-y*eps**2,-x*eps**2))),f=outer(Fcell,16),marks=marks))
 print(json.dumps(dict(cells=out,
   omitted_positive_factor={"scale":"epsilon^2 * sqrt(det Q D Q)", "lower":"epsilon^2 * gap^7774",
   "upper":"epsilon^2 * 9^7774","epsilon":str(eps),"gap":str(gap),
   "usage":"multiply raw mark boxes by this positive factor, Pf by epsilon^2 times this factor, and D/B by its square"},
   scope="Fixed original N6 field only; exact outward rational cells; no sampling or ensemble claim."),indent=2))
if __name__=="__main__":main()
