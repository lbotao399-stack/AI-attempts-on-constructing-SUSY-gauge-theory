"""Independent exact finite checks; not a proof of transfer asymptotics."""
from pathlib import Path
from hashlib import sha1
from itertools import product
from fractions import Fraction as Q
from random import Random
import numpy as np
here=Path(__file__).resolve().parent; root=here.parent
pins={
"r131_research/ward_bfermion_current131.md":"60b40158c920e289c5cba45b8865047b4947e3a6",
"r128_leads/flat_replay/all_slab_majorana_transfer.md":"e43f6139774cd87ca54f764fa8f9705667c8726c",
"r128_leads/flat_replay/source_transfer_theorem.md":"75324f1cb1179284b54652d2eb2dc8f16e2087a5",
"r130_research/ward_middle130.md":"b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f",
"r130_research/ward_second_score130.md":"9162b6e81279cf8e0eb2839332e5d56167f87305",
"r117_research/sandwich117.md":"e91501096e72978cbbaed5c09857360d7c7a5d45",
"r116_research/hessian_candidate116.md":"08adb4dee4839c4e14df91edc954df05e4445e87",
"r129_research/ward_residual129.md":"e20bacc705c5302dfc4cd4165ab1fa3275c0736e",
"r127_research/ward127.md":"b2632951aa62365ef79267b0f9095ae3464ac8be"}
for file,pin in pins.items():
 name=Path(file).name
 paths=[here/name,root/file]
 if name=='all_slab_majorana_transfer.md':paths.append(here.parents[2]/'n1/research/continuum_20261124/all_slab_majorana_transfer.md')
 elif name=='source_transfer_theorem.md':paths.append(here.parents[2]/'archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md')
 b=next(x for x in paths if x.is_file()).read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin,file
# Actual quaternion Wilson kernel ratio at later and earlier cuts. Independent
# normalized generator (-i sigma_a/2) and original plaquette f=(P-P^-1)/2.
Qv=lambda *s:tuple(Q(t) for t in s)
def mul(a,b):
 w,x,y,z=a;v,i,j,k=b
 return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)
def iv(a):return (a[0],-a[1],-a[2],-a[3])
pool=[Qv(1,0,0,0),Qv('1/2','1/2','1/2','1/2'),Qv('3/5','4/5',0,0),Qv('3/5',0,'4/5',0),Qv('-3/5',0,0,'4/5'),Qv(0,1,0,0),Qv('1/2','-1/2','1/2','-1/2')]
ratio=0
for g,h,j in product(pool,repeat=3):
 for a in range(1,4):
  Gen=tuple(Q(1,2) if k==a else Q(0) for k in range(4))
  p=mul(h,iv(g));r=mul(j,iv(h))
  # E^- for g->h, E^+ for h->j. Both same chronological convention.
  e_minus=-4*mul(Gen,p)[0]; e_plus=-4*mul(Gen,r)[0]
  assert e_minus==2*p[a] and e_plus==2*r[a]
  assert (e_plus-e_minus)/2==r[a]-p[a]
  ratio+=1
# Noncommuting rational finite ring words. K commutes with both gradients,
# W_x and W_y are deliberately noncommuting generic matrix spectators.
arr=lambda a:np.array(a,dtype=object)
I=arr([[Q(1),0],[0,Q(1)]]);D=arr([[0,Q(1)],[-Q(1),0]])
Dx=np.kron(D,I);Dy=np.kron(I,D); K=5*np.kron(I,I)+Dx@Dy
assert np.array_equal(Dx@Dy,Dy@Dx)
assert np.array_equal(K@Dx,Dx@K) and np.array_equal(K@Dy,Dy@K)
rng=Random(95131)
adjacent=0; different=0
def comm(A,B):return A@B-B@A
for _ in range(36):
 W=arr([[Q(rng.randrange(-3,4)) for _ in range(4)] for _ in range(4)])
 U=arr([[Q(rng.randrange(-3,4)) for _ in range(4)] for _ in range(4)])
 assert np.array_equal(comm(Dx,W)@K@comm(Dy,U),
    Dx@W@K@Dy@U-Dx@W@K@U@Dy-W@K@Dx@Dy@U+W@Dx@K@U@Dy)
 assert np.array_equal(comm(Dx,comm(Dy,W)),
    Dx@Dy@W-Dx@W@Dy-Dy@W@Dx+W@Dx@Dy)
 different+=int(not np.array_equal(W@U,U@W)); adjacent+=1
assert different==36
# Matrix-valued independent chart jets (angular generators on distinct links).
# Check the exact same-center identity V_y V_x + cross derivatives, including
# F inverse derivatives and order. F jets at origin arbitrary rational, F0 positive.
def inv(M):
 a,b,c,d=M.flat
 return arr([[d,-b],[-c,a]])/(a*d-b*c)
matrixjets=0;wrong_order=0
for _ in range(72):
 F=arr([[Q(6),Q(1)],[Q(1),Q(5)]]); Fi=inv(F)
 def jet():
  a,b,c=[Q(rng.randrange(-4,5)) for _ in range(3)]
  return arr([[a,b],[b,c]])
 Fx,Fxx,Fy,Fyy,Fxy,Fxxy,Fxyy,Fxxyy=[jet() for _ in range(8)]
 mx,my=[Q(rng.randrange(-3,4)) for _ in range(2)]
 Ay=Fyy+my*Fy; A1=Fxyy+my*Fxy; A2=Fxxyy+my*Fxxy
 Vi=Ay@Fi; Vx=(Fxx+mx*Fx)@Fi; Mx=Fx@Fi
 I1=-Fi@Fx@Fi; I2=2*Fi@Fx@Fi@Fx@Fi-Fi@Fxx@Fi
 V1=A1@Fi+Ay@I1; V2=A2@Fi+2*A1@I1+Ay@I2
 exact=(A2+mx*A1)@Fi
 pred=Vi@Vx+(V2+mx*V1)+2*V1@Mx
 assert np.array_equal(exact,pred)
 wrong_order+=int(not np.array_equal(exact,Vx@Vi+(V2+mx*V1)+2*V1@Mx))
 matrixjets+=1
assert wrong_order>60
# Site arc/DC ratio algebra and bounded gap conversion using h <= (1-q)/q.
spectral=0
for q,z,N in product([Q(i,40) for i in range(1,40)], [Q(1,10),Q(1),Q(2),Q(4)],[4,8,32]):
 h=(1-q)/q; F=(1-q**N)*(1-q*q)/((1-q)**2+q*z)
 dc=(1-q**N)*(1+q)/(1-q)
 assert h*h*dc/F==h*h*((1-q)**2+q*z)/(1-q)**2
 assert h*h*dc/F<=(1+z)/q**2
 spectral+=1
print(f'PASS {len(pins)} input pins; {ratio} genuine SU(2) cut orientation checks; {adjacent} shared-cut and double-commutator ring tests with noncommuting spectators; {matrixjets} noncommuting inverse-matrix jet products ({wrong_order} distinguish reversed order); {spectral} hard/DC ratios.')
