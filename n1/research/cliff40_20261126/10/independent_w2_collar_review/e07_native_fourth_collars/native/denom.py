import argparse, contextlib, io, json, runpy,sys,time
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
import numpy as np
from mpmath import iv, mp
from check import pts, haar
arg=argparse.ArgumentParser();arg.add_argument('base',type=Path);arg.add_argument('legacy');arg.add_argument('--index',type=int,default=5);arg.add_argument('--batch',nargs=2,type=int);a=arg.parse_args()
assert sha256(a.base.read_bytes()).hexdigest()=='c129963c5b9c737ee5c83c7c5b28647f9a0438cc83bd84d65c5e4337e36f09cd'
sys.argv=[str(a.base),a.legacy]
with contextlib.redirect_stdout(io.StringIO()):
 txt=a.base.read_text(); stop=txt.index('d=(1+np.sqrt(5))/2;vv=[]')
 env={'__name__':'native_pinned_prefix','__file__':str(a.base)}
 exec(compile(txt[:stop],str(a.base),'exec'),env)
t=time.monotonic()
iv.dps=38; mp.dps=60
I,C=iv.mpf,iv.mpc
def F(x):
 x=Fraction(x);return I(x.numerator)/x.denominator
def z(x):return C(float(x.real),float(x.imag))
def bnds(x):return [str(mp.mpf(q._mpi_[0])) for q in [x.a,x.b]]
def exact(x):
 s,a,e,_=x._mpi_[0]
 return Fraction((-1)**s*a)*Fraction(2)**e
def norm(x):return max(abs(mp.mpf(p)) for p in bnds(abs(x)))
root=[iv.exp(C(0,iv.pi*I(k)/36)) for k in range(72)]
k=env['x']; ex=k.copy();ex[:,0]=12*k[:,0]+6+2*k[:,1];ex[:,1:]=12*k[:,1:]
m=-F(Fraction(1,5184))
tab=[]; rmax=mp.mpf(0)
for u in ex:
 cc=[root[j%72] for j in u]
 S=[v.imag for v in cc];A=m+sum(1-v.real for v in cc);D=A*A+sum(v*v for v in S)
 assert D.a>0
 # Anti-periodic screw shift D_f G_f = I exactly before numeric enclosure
 v=[A/D]+[s/D for s in S]
 checks=[A*v[0]+sum(x*y for x,y in zip(S,v[1:]))-1]
 checks += [A*v[j+1]-S[j]*v[0] for j in range(4)]
 checks += [S[j]*v[k+1]-S[k]*v[j+1] for j in range(4) for k in range(j+1,4)]
 assert all(x.a<=0<=x.b for x in checks)
 rmax=max(rmax,*(norm(q) for q in checks))
 tab.append(v)
assert rmax<mp.mpf('1e-34')
xx=k[env['I']]
GAMMA=env['GAMMA']
from functools import lru_cache
@lru_cache(None)
def G(d):
 e=ex@np.array(d)
 v=[C(0)]*5
 for t,j in zip(tab,e):
  q=root[j%72]
  for b in range(5):v[b]+=q*t[b]
 out=[[sum(((v[0] if i==j else 0),)+tuple(z(-1j*GAMMA[g,i,j])*v[g+1] for g in range(4) if GAMMA[g,i,j]))/1296 for j in range(4)] for i in range(4)]
 return out
KG=GAMMA[1]; sp=[]
for w in [-1,1]:
 sp.append([[z(KG[i,j+2])*w/iv.sqrt(I(2)) if i<2 else (1/iv.sqrt(I(2)) if i==j+2 else 0) for j in range(2)] for i in range(4)])
# sparse columns and rows with explicit exact projected-spin convention
nc=len(xx)*12; P=36
def sparse_env(U):
 return [[(int(i),z(U[i,j])) for i in np.flatnonzero(U[:,j])] for j in range(U.shape[1])]
def mk(src,end):
 L=[[] for _ in range(P)]; R=[[] for _ in range(P)]
 for h in range(3):
  for w,(u,v) in enumerate([(src[h],end[h]),(end[h],src[h])]):
   u=np.searchsorted(env['I'],u);v=np.searchsorted(env['I'],v)
   for j,c,i in __import__('itertools').product(range(2),range(3),range(4)):
    o=12*h+6*w+3*j+c
    if sp[w][i][j]:
     L[o].append((12*u+3*i+c,sp[w][i][j]));R[o].append((12*v+3*i+c,sp[w][i][j]))
 return L,R
def ct(v):
 return [[(i,z.conjugate() if isinstance(z,complex) else C(z.real,-z.imag)) for i,z in q] for q in v]
def dot(a,b):
 s=C(0)
 for u,w in a:
  for v,z in b:
   if u%3==v%3:
    x,y=u//12,v//12
    s+=w*G(tuple(xx[x]-xx[y]))[u//3%4][v//3%4]*z
 return s
def batch(L,R):return [[dot(a,b) for b in R] for a in L]
LL,RR=mk(env['src'],env['end']); RR=ct(RR)
B0=[sparse_env(x) for x in env['B0']]
B3=[sparse_env(x.T) for x in env['B3']]
K=batch(RR,LL)
def mix(b,v):
 return [[(i,w*c) for x,c in zip(b,v) if c!=0 for i,w in x[j]] for j in range(4)]

from math import factorial
def ol(x):return exact(x.b)
def lo(x):return exact(x.a)
def sqr(z):
 return z.real**2+z.imag**2
num=sum((sqr(z) for u in K for z in u),I(0))
diag=[K[j][j] for j in range(len(K))]
cap=sum(max(Fraction(0),ol(z.real)) for z in diag)
fnet=36+8*cap+4*ol(num)
# Trace Delta <=4 for each spin lobe, so 1/3 tightens baseline 2ReTr Delta K.
ftight=36+Fraction(8,3)*cap+4*ol(num)
print('frobeniusK2',str(lo(num)),str(ol(num)),float(ol(num)))
print('positive diag K',str(cap),float(cap),'tight F^2',float(ftight),'naive F2',float(fnet))
print('upper pf estimate',float((ftight/36)**9))
print('diag max/min',max(ol(z.real) for z in diag),min(lo(z.real) for z in diag))
from check import physical_weights,moments,I as TI,pts
# Validate exact color diagonal structure by construction of M from free color identity,
# and independently check all interval sampled copies bracket their model differences.
flat=lambda i,c:3*i+c
stats=[]
for i in range(12):
 ki=K[flat(i,0)][flat(i,0)]
 row=I(0)
 for j in range(12):
  z=K[flat(i,0)][flat(j,0)]
  row+=sqr(z)
  for c in range(3):
   for d in range(3):
    R=K[flat(i,c)][flat(j,d)]
    e=R-z if c==d else R
    assert e.real.a<=0<=e.real.b and e.imag.a<=0<=e.imag.b
 assert ol(ki.real)+ol(row)<0
 stats.append((lo(ki.real),ol(ki.real),ol(row)))
q=Fraction(46,100)
assert 4*ol(num)<q*q
# Each spin port has Delta=I-R and T=Tr Delta=4(1-x^2), exact.
# L and A below are rigorous affine upper/lower logs of Pf ratio.
lweights=[(-a+c/(1-q))/2 for a,b,c in stats]
aweights=[(-b-c)/2 for a,b,c in stats]
assert min(aweights)>0
amax=4*sum(aweights)
assert amax<1
weights=physical_weights()
def f(K):
 return sum((w*TI(v) for w,v in zip(weights,K)),TI(0))
zeta=Fraction(3,100)
cst=f([1 for p in pts])
dot_x=f([v[0]**2 for v in pts])
dot_y=f([v[1]**2 for v in pts])
def tailenv(x):
 return TI(x.l-zeta,x.h+zeta)
kernel=tailenv(cst)
Q,S=[tailenv(x).div(kernel) for x in [dot_x,dot_y]]
R=moments(32)[2,0]
MT=[TI(4*(1-U.h),4*(1-U.l)) for U in [Q,S,R]]
assert all(0<=E.l<=E.h<=4 for E in MT)
Lexp=sum((TI(lweights[i])*MT[i//4] for i in range(12)),TI(0))
Aexp=sum((TI(aweights[i])*MT[i//4] for i in range(12)),TI(0))
pflo=1-Lexp.h
pfhi=1-(1-amax/2)*Aexp.l
assert 0<pflo<pfhi<1
DL,DH=kernel.l*pflo,kernel.h*pfhi
fixed=json.loads(Path('verified.json').read_text())['result']
NL,NH=map(Fraction,fixed['numerator_all_harmonics'])
assert NL>0
assert DH<Fraction(3000*5**18)
print(json.dumps({'status':'CERTIFIED_FIXED_NATIVE_FIBRE_NOT_FULL_THERMAL','kernel_mean':[str(kernel.l),str(kernel.h)],'kernel_mean_display':[float(kernel.l),float(kernel.h)],'T_means_display':[[float(u.l),float(u.h)] for u in MT],'log_D_remainder_radius':str(q),'negative_diag_plus_row_upper_display':float(max(b+c for a,b,c in stats)),'pf_mean_relative_bare_weight_bounds':[str(pflo),str(pfhi)],'pf_mean_display':[float(pflo),float(pfhi)],'denominator_ratio':[str(DL),str(DH)],'denominator_ratio_display':[float(DL),float(DH)],'normalized_true_fibre_mark':[str(NL/DH),str(NH/DL)],'normalized_true_fibre_mark_display':[float(NL/DH),float(NH/DL)],'large_factors':0,'replayed_nodes':0,'seconds':time.monotonic()-t}))
# Bind the weighted numerator input to the prior full 70-point directed replay.
certpath=Path('verified.json')
assert sha256(certpath.read_bytes()).hexdigest()=='ec0c6a0e2663a1b9163f2c2b1f311190831007cbefd66dbfa3d671acea72f681'
# Actual omitted raw temporal link, far enough not to touch any variable-link plaquette.
sid=lambda v: int(np.ravel_multi_index(v,(6,)*4))
omit=(sid((4,3,3,3)),0)
var={(int(k),1) for k in env['src']}
P0,M0=env['plus'],env['minus']
frozen_plaquettes=[]
for u in range(1296):
 for i in range(4):
  for j in range(i+1,4):
   w=u; face=[]
   for k,eps in [(i,1),(j,1),(i,-1),(j,-1)]:
    if eps==1:face.append((w,k));w=int(P0[w,k])
    else:w=int(M0[w,k]);face.append((w,k))
   assert w==u
   if omit in face:
    assert not var.intersection(face)
    frozen_plaquettes.append((u,i,j))
assert len(frozen_plaquettes)==6
assert omit[1]==0 and all(i!=0 and j!=0 for i,j in env['PLANES'][3:])
def source_sq(xs):
 return sum(Fraction(float(z.real))**2+Fraction(float(z.imag))**2 for x in xs for z in x.flat)
from math import isqrt
ss0=source_sq(env['B0']);ss3=source_sq(env['B3'])
assert ss0.denominator==1 and ss3.denominator==1
source_bound=Fraction(isqrt(int(ss0*ss3))+1,216)
Mcap=9*source_bound
chosen=None
for k in range(8,80):
 eps=Fraction(1,2**k); a=18*eps
 plus=(1+a)**6; minus=(1-a)**6
 mark_change=162*source_bound*eps/(1-a)
 raw_loss=DH*(Mcap*max(plus-1,1-minus)+plus*mark_change)
 if raw_loss<NL/2:
  chosen=(eps,plus,minus,mark_change,raw_loss);break
assert chosen
eps,plus,minus,mark_change,raw_loss=chosen
shift_N=(NL-raw_loss,NH+raw_loss);shift_D=(DL*minus,DH*plus)
assert shift_N[0]>0 and shift_D[0]>0
print(json.dumps({'status':'ONE_OMITTED_RAW_LINK_POSITIVE_HAAR_NOT_AMBIENT_VOLUME','omitted_link':[4,3,3,3,0], 'disjoint_wilson_faces':len(frozen_plaquettes),'source_exact_squared_norm':[str(ss0),str(ss3)],'source_product_over216_upper':str(source_bound),'radius_chord':str(eps),'radius_chord_display':float(eps),'numerator_loss_cap_display':float(raw_loss),'haar_mass_strict_lower':str(eps**3/48),'haar_mass_display_lower':float(eps**3/48),'new_conditional_mark_display':[float(shift_N[0]/shift_D[1]),float(shift_N[1]/shift_D[0])],'new_conditional_mark_exact':[str(shift_N[0]/shift_D[1]),str(shift_N[1]/shift_D[0])]}))
# Product box for ALL omitted raw links at once; bound the actual Wilson ratio,
# not a frozen prefactor. The three active links are compared pointwise.
V=1296; nz=12*V; J=4*V-3
assert nz//2==7776 and J==5181 and 216*48**2<720**2
# Wilson variation per plaquette <=4eps; native 8 shifts each contribute <=2eps.
cW=8*6*V*4
cPf=(nz//2)*9*16
old_t0,old_t3=isqrt(int(ss0))+1,isqrt(int(ss3))+1
for k in range(32,100):
 ep=Fraction(1,2**k)
 a=144*ep
 drel=(cW+cPf)*ep
 if drel>=1:continue
 difF=720*ep
 dG=1296*ep/(1-a)
 dMark=(difF*9/(1-a)*(old_t0+difF)+old_t3*dG*(old_t0+difF)+old_t3*9*difF)/216
 loss=DH*(Mcap*drel+dMark)/(1-drel)
 if loss<NL/2:break
else:raise ArithmeticError('no ambient radius')
num_l=NL-loss; Z_h=DH/(1-drel)
assert num_l>0
assert 2**100000<10**30103
exp10=((3*k+6)*J*30103+99999)//100000
print(json.dumps({'status':'POSITIVE_ORIGINAL_AMBIENT_PATCH_CONTRIBUTION_NOT_THERMAL_SIGN','all_omitted_SU2_links':J,'radius_chord':str(ep),'radius_chord_display':float(ep),'Haar_mass_bound_formula':f'(2^(-{3*k})/48)^{J}','Haar_mass_strictly_greater_than_10_to_power':-exp10,'wilson_log_lipschitz':cW,'pf_ratio_binomial_constant':cPf,'denominator_upper_relative_to_base_display':float(Z_h),'marked_numerator_loss_cap_display':float(loss),'true_weighted_conditional_mark_strict_lower':str(num_l/Z_h),'true_weighted_conditional_mark_lower_display':float(num_l/Z_h),'new_factors':0}))
