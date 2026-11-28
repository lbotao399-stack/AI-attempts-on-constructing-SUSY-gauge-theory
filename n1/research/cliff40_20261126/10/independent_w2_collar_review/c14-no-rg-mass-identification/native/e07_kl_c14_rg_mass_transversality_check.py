from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256
from mpmath import iv
import json
iv.dps=56
A=lambda r:iv.mpf(r.numerator)/r.denominator if isinstance(r,F) else iv.mpf(r)
N=9
J=[[iv.mpf(0)for _ in range(2)]for _ in range(2)]
dump=[]
# Actual unrotated flat-U W2 cover fine=27, coarse=9, original AP time.
# All color sectors neutral at U=I. AP shortest lift and zero transverse
# momentum here match prior verified temporal moment on neutral channel.
for j in range(N):
 s=F(2*j+1,2);k=2*iv.pi*A(s)/N
 C=[];S=[]
 for beta in product(range(3),repeat=4):
  u=[2*iv.pi*A((s if i==0 else F(0))+N*beta[i])/(3*N) for i in range(4)]
  C0=list(map(iv.cos,u));v=list(map(iv.sin,u))
  w=sum(1-a for a in C0)
  ww=iv.mpf(1)
  for a in C0:ww*=((1+2*a)/3)**2
  H=w*w+sum(z*z for z in v)
  assert H.a>0
  C.append((ww,w,H));S.append(v)
 assert iv.mpf('.999999999999')<sum(a for a,*_ in C).a and sum(a for a,*_ in C).b<iv.mpf('1.000000000001')
 a=sum(ww*w/H for ww,w,H in C)
 d=sum(ww*(H-2*w*w)/H**2 for ww,w,H in C)
 b=[sum(ww*v[i]/H for (ww,w,H),v in zip(C,S))for i in range(4)]
 e=[sum(-2*ww*w*v[i]/H**2 for (ww,w,H),v in zip(C,S))for i in range(4)]
 for i in range(1,4):assert b[i].a<=0<=b[i].b and e[i].a<=0<=e[i].b
 u=1+a;v=u*u+sum(x*x for x in b);vv=2*u*d+2*sum(x*y for x,y in zip(b,e))
 L=3*u/v;Lt=3*(d*v-u*vv)/v**2
 T=3*b[0]/v;Tt=3*(e[0]*v-b[0]*vv)/v**2
 wt=sum(iv.cos(k*r)for r in range(-4,5))/N
 wz=sum(r*iv.sin(k*r)for r in range(-4,5))/N
 J[0][0]+=wt*L;J[0][1]+=wt*Lt
 J[1][0]+=wz*T;J[1][1]+=wz*Tt
 dump.append([x._mpi_ for x in (L,Lt,T,Tt)])
(m,dm),(z,dz)=J
assert z.a>0
xx=m/z;dx=(dm*z-m*dz)/z**2
assert dx.a>iv.mpf('2.9')
def enc(x):return x._mpi_
# Independent logical separation at this physical field: each native
# clover is zero; C14's magnetic B, full marked C vanish for all m.
lib=Path('e07_kl_wide_x_sphere_mass4n_a1_0.py')
native=Path('pinned_w2')
refs=[lib,*[native/k for k in ('extraction.md','posterior.md','Block.lean.txt')]]
assert 'curv(U,orig).items()if pl in PLANES[3:]' in lib.read_text()
# Exact temporal alias control: t^3=z, reduced numerator of
# 3*G*(a^3-z)=3a^2+a(2+z)+1+2z. S(m,z)=9(a^3-z)/[...].
f0={0:F(9),1:F(-9)}; d0={0:F(9)}; df={0:F(27)}; dfden={0:F(17),1:F(1)}
def prod(a,b):
 z={}
 for k,c in a.items():
  for u,v in b.items():z[k+u]=z.get(k+u,F(0))+c*v
 return z
A0=prod(df,d0);A1=prod(f0,dfden)
S0={k:v/9 for k,v in f0.items()}
Sd={k:(A0.get(k,F(0))-A1.get(k,F(0)))/81 for k in A0.keys()|A1.keys()}
def read0(D):return sum(D.values())
def read1(D):return -sum(k*v for k,v in D.items())
exact=[read0(S0),read1(S0),read0(Sd),read1(Sd)];assert exact==[0,1,3,-2]
for x,y in zip((m,z,dm,dz),exact):assert x.a<=A(y)<=x.b
out=dict(observable='native_ratio3_pre_berezin_canonical_mI_over_Z0',law='pointwise_flat_fine_field',scope='genuine flat U fixed field fine27/coarse9 AP actual ratio-three W2, V=I and bare m0; pointwise before Haar/tag integration, not physical averaged or RG transversality',coordinate='ap_shortest_lift_temporal_Z0',mI=enc(m),Z0=enc(z),mI_prime=enc(dm),Z0_prime=enc(dz),ratio=enc(xx),ratio_prime=enc(dx),local_C14_zero_due_to_clover=True,exact_alias_m_Z_mprime_Zprime=list(map(str,exact)),slice=dump,pins={str(p):sha256(p.read_bytes()).hexdigest()for p in refs})
Path('e07_kl_c14_rg_mass_transversality_check.json').write_text(json.dumps(out,indent=2)+'\n')
print('pointwise actual fixed U W2 mI, Z0, mIprime, Z0prime, normalized prime',m,z,dm,dz,dx)
