from mis import *
from itertools import combinations
N=18;VS=N**3;t0=F(1,10**7)
c0,s0=(1-t0*t0)/(1+t0*t0),2*t0/(1+t0*t0)
assert c0*c0+s0*s0==1
def shift(x,i,s):
 y=list(x);y[i]=(y[i]+s)%N;return tuple(y)
def s1(x):return 1 if x==1 else -1 if x==N-1 else 0
def s2(x):return 1 if x==0 else -1 if x==N-1 else 0
def link(x,i):return s1(x[0])*s2(x[1])*s1(x[2]) if i==1 else 0
def refl(x,i):return shift(x,i,-2*x[i])
def field(x,ij):
 i,j=ij; base=((i,1),(j,1),(i,-1),(j,-1));fs=F(0)
 for k in range(4):
  arg=0;y=x
  for mu,sg in base[k:]+base[:k]:
   if sg==-1:y=shift(y,mu,-1)
   arg+=sg*link(y,mu)
   if sg==1:y=shift(y,mu,1)
  assert y==x and abs(arg)<=2
  fs+=({0:0,1:s0,-1:-s0,2:2*c0*s0,-2:-2*c0*s0}[arg])/2
 return fs
ix=tuple(product(range(N),repeat=3)); pairs=((0,1),(0,2),(1,2));Fout={ij:{x:field(x,ij) for x in ix} for ij in pairs}
assert not any(Fout[0,2].values())
assert Fout[0,1][(0,1,1)]!=0
for ij,par in [((0,1),(1,-1,-1)),((1,2),(-1,-1,1))]:
 assert all(Fout[ij][refl(x,i)]==s*Fout[ij][x] for i,s in enumerate(par) for x in ix)
assert all(link((0,0,0),i)==link(shift((0,0,0),i,-1),i)==0 for i in range(3))
nn=sum(f*f for fs in Fout.values() for f in fs.values())/VS
assert nn>0
Mmin=nn/(28*8**6)
k=6*N*sum(link(x,1)!=0 for x in ix)
assert k==864
pD=200*8*t0
prob=q[0]*(1-k*pD)**2
assert prob>F('.014')
# Optional uniformly positive exterior neighborhood on exact field and selected free q.
delta=F(1,10**42)
assert F(10**9)*delta<Mmin/2
# Whole-field gap, sign and conditional normalization stay continuous uniformly in q.
print(json.dumps(dict(original_N=N,m=str(m),static_Cartan_spatial_link_parameter=str(t0),spatial_nonI_per_slice=k//(6*N),nonzero_clover_sites_by_plane=[sum(v!=0 for v in Fout[ij].values()) for ij in pairs],rho_normalized_magnetic_source_norm_sq=float(nn),all_three_exact_raw_marks_strict_lower=float(Mmin),conditional_native_weak_probability_lower=float(prob),all_three_unnormalized_weak_over_common_Z_conditional_lower=float(prob*Mmin),q_independent_marks=True,ambient_outer_integral_done=False),indent=2))
rho=400*16*delta; kfull=6*N**4
assert (1-kfull*rho)**2/expu(288*delta)>F('.999999')
cap_prob=(prob-1024*delta)*(1-kfull*rho)**2/expu(288*delta)
assert cap_prob>F('.014')
assert cap_prob*(Mmin-F(10**9)*delta)>F('1.55e-25')
print(json.dumps(dict(actual_exterior_positive_Haar_cap_chord=str(delta),every_other_temporal_line_strong=True,weak_mark_div_conditional_Z_uniform_lower='1.55e-25',ambient_mark_nonzero_not_asserted=True),indent=2))
