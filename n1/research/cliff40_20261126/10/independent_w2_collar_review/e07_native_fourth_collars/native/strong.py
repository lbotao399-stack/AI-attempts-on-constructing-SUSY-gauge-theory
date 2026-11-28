import contextlib,io,runpy,sys,json
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
base=Path(__file__).resolve().parent/'denom.py'
assert sha256(base.read_bytes()).hexdigest()==sys.argv[1]
sys.argv=[str(base)]+sys.argv[2:]
with contextlib.redirect_stdout(io.StringIO()):c=runpy.run_path(base,run_name='__main__')
g=c['env']; P,M=g['plus'],g['minus']; face_hist=[0]*5
V=1296;n=12*V;J=4*V-3
active={(int(q),1) for q in g['src']}
for u in range(V):
 for i in range(4):
  for j in range(i+1,4):
   w=u; face=[]
   for k,e in [(i,1),(j,1),(i,-1),(j,-1)]:
    if e==1:face.append((w,k));w=int(P[w,k])
    else:w=int(M[w,k]);face.append((w,k))
   assert w==u
   face_hist[len(set(face)&active)] += 1
assert sum(face_hist)==7776
# Explicit disjoint length-3 paths in native raw space, including actual edge identities.
for u,_ in sorted(active):
 x=int(P[u,2]);y=int(P[x,1]);z=int(M[y,2])
 assert z==P[u,1]
 assert {(u,2),(x,1),(z,2)}.isdisjoint(active)
 # Spatial shifts preserve lattice time, temporal shifts/odd-screw preserve sums on each slice.
 assert all(g['x'][v,0]==g['x'][u,0] for v in (x,y,z))
assert len({int(g['x'][u,0]) for u,_ in active})==3
# exact 1-sqrt(3)/2>1/8; m+W>1/9.
assert F(3,4)<F(7,8)**2 and F(1,8)-F(1,5184)>F(1,9)
W1=8*sum((4-a)*count for a,count in enumerate(face_hist) if a)
W2=8*8*face_hist[0]
free2=8*V*16
rank_linear=36*(9+2)*8
NL,NH,DL,DH=[c[x] for x in ('NL','NH','DL','DH')]
old0,old3=[isqrt(int(c[x]))+1 for x in ('ss0','ss3')]
for k in range(16,70):
 ep=F(1,2**k)
 q=72*ep
 if q>=1:continue
 # trace of rank36 update + color trace of free part; geometric tail of trace log.
 pf_log=(rank_linear*ep+free2*ep**2+n*q*q/(2*(1-q)))/2
 wl=W1*ep+W2*ep**2
 r=pf_log+wl
 if r>=1:continue
 src=720*ep
 ig=576*ep/(1-q)
 dmark=(src*9/(1-q)*(old0+src)+old3*ig*(old0+src)+old3*9*src)/216
 lost=DH*(c['Mcap']*r+dmark)/(1-r)
 if lost<NL/2:break
else: raise ArithmeticError('no valid cap')
assert 2**100000<10**30103
exp10=((3*k+6)*J*30103+99999)//100000
Zhi=DH/(1-r)
quo=(NL-lost)/Zhi
assert quo>0
out=dict(status='STRICT_POSITIVE_TRUE_NATIVE_AMBIENT_PATCH_ONLY',active_plaquette_hist=face_hist,spatial_detours=3,source_base_spectral_gap='m+1/8>1/9',max_quaternion_chord=str(ep),dyadic_exponent=k,unchanged_reference_ratio=[str(1-r),str(1/(1-r))],original_weight_ratio_display=[float(1-r),float(1/(1-r))],wilson_c1=W1,wilson_c2=W2,logdet_rank36_c1=rank_linear,logdet_free_c2=free2,haar_mass_strictly_gt_10_to=-exp10,raw_numerator_loss_display=float(lost),mark_lower_exact=str(quo),mark_lower_display=float(quo),no_factors_or_original_70_nodes_rerun=True)
# Optional true torus-normalized positive patch contribution, using known Z_signed>0
# and the elementary absolute upper 8^7776. No information about complement.
_,W0=g['curvature'](g['defect'],g['geo'])
W0=int(W0); assert W0==24
C0=W0+3+5+4+1
assert C0==37
assert NL-lost>F(1,10**6)
pi_exp=4*(n//2)+2*8*C0
torus_exp=exp10+6+(pi_exp*30103+99999)//100000
out.update(reference_Wilson_action_integer=W0,reference_wilson_constant_exponent=8*C0,
 corrected_positive_patch_over_original_Z_strictly_gt_10_to=-torus_exp,
 torus_bound_scope='uses prior true signed Z>0, no full signed mark')
print(json.dumps(out))
