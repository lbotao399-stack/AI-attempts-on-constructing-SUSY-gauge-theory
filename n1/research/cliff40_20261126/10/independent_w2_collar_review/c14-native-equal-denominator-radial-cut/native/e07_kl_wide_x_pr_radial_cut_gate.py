from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
import json
from mpmath import iv
iv.dps=50
read=lambda a:iv.make_mpf(tuple(tuple(v)for v in a))
def ivf(v):
 q=F(v);return iv.mpf(q.numerator)/q.denominator
P=Path('e07_kl_wide_x_complete_pr_radial_gate.json')
R=Path('e07_kl_wide_x_complete_r_radial_rule.json')
R0=json.loads(R.read_text())
pad=ivf(json.loads(P.read_text())['transport_cost'])
en=ivf(F('.0009'))
U0=(1-(1-en**2)/(1+en**2))/ivf('.000002')
loc=[iv.mpf(0),*[read(w)for w in R0['nodes']],U0,iv.mpf(1)]
# Solve p radial moments for exact affine Q (not independent p mixtures).
p0=F('.0009');p1=F('.00099')
x=lambda z:((1-z*z)/(1+z*z))**2
a=lambda z:(2*z/(1+z*z))**2*(1-z*z)/(1+z*z)
A=read(R0['p_a']); AX=read(R0['p_ax'])
t=(AX-ivf(x(p0))*A)/ivf(x(p1)-x(p0))
w0=(A-t)/ivf(a(p0)); w1=t/ivf(a(p1))
sources={}
def readF(path):
 P=Path(path);sources[P.name]=sha256(P.read_bytes()).hexdigest()
 d=json.loads(P.read_text());assert len(d['nodes'])==72
 return read(d['even'])
def path(i,j):
 if j==0:return f'e07_kl_wide_x_directed_cofactor_rpoly_{2*i}.json'
 if j==5:return f'e07_kl_wide_x_directed_cofactor_rpoly_{2*i+1}.json'
 if j==4:return 'e07_kl_wide_x_directed_cofactor'+ ('_radp_2' if i else '')+'.json'
 return f'e07_kl_wide_x_directed_cofactor_fullr_{i*3+j-1}.json'
Y=[w0*readF(path(0,j))+w1*readF(path(1,j))for j in range(6)]
co=[iv.mpf(0)for _ in loc]
for i,w in enumerate(loc):
 p=[iv.mpf(1)]
 for j,z in enumerate(loc):
  if i==j:continue
  q=[iv.mpf(0)for _ in range(len(p)+1)]
  for k,x in enumerate(p):q[k]-=z*x/(w-z);q[k+1]+=x/(w-z)
  p=q
 for k,x in enumerate(p):co[k]+=x*Y[i]
evalp=lambda u:sum(c*u**i for i,c in enumerate(co))
for u,y in zip(loc,Y):
 d=evalp(u)-y
 assert d.a<=0<=d.b
Dmin=co[1].a+sum(min(c.a,iv.mpf(0))*i for i,c in enumerate(co[2:],2))
Dmax=co[1].b+sum(max(c.b,iv.mpf(0))*i for i,c in enumerate(co[2:],2))
assert Dmax<0
# Exact rational grid only chooses the reporting cuts, proof of sector
# signs is analytic (strict monotone frozen polynomial + uniform pad).
L=last=F(0); Rhi=F(1); roots=[]
for i in range(1001):
 u=F(i,1000); y=evalp(ivf(u))
 if y.a>0:L=u
 if y.b<0 and Rhi==1:Rhi=u
 if y.a>pad:last=u
Rh=next(F(i,1000) for i in range(1001) if evalp(ivf(F(i,1000))).b<-pad)
assert evalp(ivf(last)).a>pad and evalp(ivf(Rh)).b<-pad
# True radial Haar/Wilson moments on a sector; no separately divided
# denominators. Tails charged using the same entire-fibre radial norm.
N=24; s=F('1e-6');k=F('96e-6');B=[F(1)]; A1=[F((-1)**j)*k**j/factorial(j)for j in range(N+1)]
for j in range(1,N+1):B.append(B[-1]*(F(1,2)-j+1)*(-s)/j)
ee=ivf(2*(s**(N+1)/(1-s)+k**(N+1)/factorial(N+1)/(1-k/F(N+2))))
kernel=[sum(ivf(A1[i]*B[j])for i in range(N+1)for j in range(N+1)if i+j==q)for q in range(2*N+1)]
def mom(s,t,k):
 s=ivf(s);t=ivf(t)
 num=sum(w*(t**(j+k+1)*iv.sqrt(t)-s**(j+k+1)*iv.sqrt(s))*ivf(F(2,2*(j+k)+3)) for j,w in enumerate(kernel))
 return iv.mpf([(num-ee).a,(num+ee).b])
norm=mom(0,1,0)
def integ(l,r):
 M=[mom(l,r,j)/norm for j in range(6)]
 val=sum(c*w for c,w in zip(co,M)); err=pad*M[0]
 return M[0],val-err,val+err
check=sum(c*(mom(0,1,j)/norm)for j,c in enumerate(co))-read(json.loads(P.read_text())['complete_radial_frozen'])
assert check.a<=0<=check.b
A=integ(0,last);B=integ(Rh,1);C=integ(last,Rh)
assert A[1].a>0>B[2].b
# Native same-D measure drift. r-neutral full-angle local Green <.41
# from disjoint x/r ports, actual remaining p/q/other defects.
Jx=2+F('.115')*2/(1-2*F('.297'));rest=F('.004002')+F('2e-8')
Lr=F('.297')+F('.124')**2*2/(1-2*F('.297'))+Jx**2*rest/(1-Jx*rest)
assert Lr<F('.41')
dl=F('.004002')
ell=4*F('.41')*dl/(1-F('.41')*dl)+48*(F('.002')**2/2+F('.002')*F('3e-9'))
assert ell<F('.00668')
rerr=ivf(1/(1-2*ell))
share=lambda G:(G[0]/(G[0]+rerr*(1-G[0])),rerr*G[0]/(rerr*G[0]+1-G[0]))
da=share(A);db=share(B)
# Signed sector comparisons use D_all, with restrained H/Wmark same as
# prior full radial proof and positive total D in the common normalization.
# Actual equal-public-D cut: D([0,u_*])=D([Rh,1]).
# Positive exact physical D and monotonic continuity guarantee unique u_*,
# bounds obtained from native D/Pf log transport (not Haar equality).
mh=B[0]
lt=F(0);rt=None
for i in range(1,int(last*1000)+1):
 u=F(i,1000); g=mom(0,u,0)/norm
 if (rerr*g).b<mh.a:lt=u
 if (g/rerr).a>mh.b:
  rt=u;break
assert lt<rt<last
equ=integ(0,lt)
eqsum=equ[1]+B[1]
assert equ[1].a>0 and eqsum.a>0
sol=dict(scope='m0 complete p, axial r cones and old-inner quiet geometry; two sectors of same original D, no entire r-angle claim',
 equal_true_D_low_cut_bracket=[str(lt),str(rt)],equal_mass_net_common_raw_lower=float(eqsum.a), equal_mass_positive_raw_lower=float(equ[1].a),equal_mass_negative_raw_lower=float(B[1].a),frozen_root_bracket=[str(L),str(Rhi)],opened_definite_positive_u_max=str(last),opened_definite_negative_u_min=str(Rh),
 derivative=[float(Dmin),float(Dmax)],full_p_r_coeff=[c._mpi_ for c in co],
 sectors_directed=[tuple(t._mpi_ for t in v) for v in (A,B,C)],positive_sector_raw_lower=float(A[1].a),negative_sector_raw_upper=float(B[2].b),middle_sector_raw_bounds=[float(C[1].a),float(C[2].b)],
 positive_same_D_all_ratio_lower=float((A[1]*4900/9).a),negative_same_D_all_ratio_upper=float((B[2]*4900/9).b),
 true_D_positive_share=[float(da[0].a),float(da[1].b)],true_D_negative_share=[float(db[0].a),float(db[1].b)],inputs=sources,
 r_caps_rule_sha=sha256(R.read_bytes()).hexdigest(),opened_pad_sha=sha256(P.read_bytes()).hexdigest())
Path('e07_kl_wide_x_pr_radial_cut_gate.json').write_text(json.dumps(sol,indent=2)+'\n')
print({k:v for k,v in sol.items()if k not in ('full_p_r_coeff','inputs')})
