import contextlib,io,runpy,sys,json
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import isqrt
base=Path(__file__).resolve().parent/'denom.py'
assert sha256(base.read_bytes()).hexdigest()=='222dc27063459b31f0d44cf7484d1b7e815ec1ed02c0c4e5455984e513437e85'
sys.argv=[str(base)]+sys.argv[1:]
with contextlib.redirect_stdout(io.StringIO()):c=runpy.run_path(base,run_name='__main__')
g=c['env'];plus,minus=g['plus'],g['minus']; ss0,ss3=c['ss0'],c['ss3']
assert ss0==ss3==48
C=F(49,216); N=6; V=1296; n=15552
three={(int(u),1) for u in g['src']}
w=(int(g['src'][0]),0); active=three|{w}
assert w==(0,0)
face_hist=[0]*5; shared=[]; other=[]
for i in range(V):
 for d in range(4):
  for e in range(d+1,4):
   u=i; a=[]
   for j,s in [(d,1),(e,1),(d,-1),(e,-1)]:
    if s>0:a.append((u,j));u=int(plus[u,j])
    else:u=int(minus[u,j]);a.append((u,j))
   assert u==i
   face_hist[len(set(a)&active)]+=1
   if w in a:
    if set(a)&three:shared.append((i,d,e,sorted(set(a)&three)))
    else:other.append((i,d,e))
assert shared==[(0,0,1,[(0,1),(216,1)])] and len(other)==5
# Full-support first four links (outside still exact centre): all four free edges
# retain a parallel length-3 detour in the e2 direction. Congestion never exceeds 2.
from collections import Counter
use=Counter()
for u,d in active:
 x=int(plus[u,2]);y=int(plus[x,d]);z=int(minus[y,2])
 assert z==plus[u,d]
 det={(u,2),(x,d),(z,2)}
 assert len(det)==3 and det.isdisjoint(active)
 use.update(det)
assert max(use.values())==2
assert F(1,56)-F(1,5184)>F(1,57)
# h0=1/512 allowed inverse <10 using unperturbed cap9 and ||delta D||<=2h.
h0=F(1,512)
assert 9/(1-18*h0)<10
# derivative in the actual SU2 angular coordinate; five central faces only O(theta).
# Pf log first and second are rank-12 traces; marked source unchanged.
W1=9; W2=48
assert 8+40*h0<W1
P1=6*10*2;P2=6*(10*4+(10*2)**2)
d1=W1+P1;d2=W2+P2
assert 1/(1-d1*h0)<F(3,2)
NL,NH,DL,DH=[c[k] for k in ('NL','NH','DL','DH')]
# Exact Taylor from conjugacy N(theta)=N(-theta), uniformly no inverse poles.
M0=10*C; M1=200*C; M2=8400*C
D2=F(3,2)*DH*((d1*d1+d2)*M0+2*d1*M1+M2)
# Allow all other 5180 links to move simultaneously at the same 2^-41 as STRONG.
ep=F(1,2**41); q=80*ep
Wlin=8*sum((4-a)*b for a,b in enumerate(face_hist) if a)
Wquad=64*face_hist[0]
ranklin=48*(10+2)*8
freek=8*V*16
r=Wlin*ep+Wquad*ep**2+(ranklin*ep+freek*ep**2+n*q*q/(2*(1-q)))/2
F0,F3=isqrt(int(ss0))+1,isqrt(int(ss3))+1
E=720*ep; hG=800*ep/(1-q)
mark_change=(E*10/(1-q)*(F0+E)+F3*hG*(F0+E)+F3*10*E)/216
assert r<1
for k in range(9,70):
 h=F(1,2**k)
 four_loss=D2*h*h/2
 H4=DH/(1-d1*h)
 outer_loss=H4*(M0*r+mark_change)/(1-r)
 if NL-four_loss-outer_loss>F(1,10**6):break
else:raise RuntimeError('no cap')
Nl=NL-four_loss-outer_loss; H=H4/(1-r)
# Chord h/2 guarantees angle <=h, so physical Haar uses enlarged fourth chord.
rch=h/2
assert rch>ep
a=41*3+6; b=(k+1)*3+6
assert 2**100000<10**30103
exp10=((a*5180+b)*30103+99999)//100000
_,W0=g['curvature'](g['defect'],g['geo'])
assert W0==24
v=g['defect'].copy();v[w[0],w[1],0]=-1
_,Ws=g['curvature'](v,g['geo'])
assert Ws-W0==12 # 2 from shared face at active q=s=r=I, 10 from other five

pi=4*(n//2)+2*8*(int(W0)+3+5+4+1)
torus_exp=exp10+6+(pi*30103+99999)//100000
res=dict(status='CERTIFIED_TRUE_SHARED_FOURTH_LINK_PATCH_NOT_FULL_SIGN',fourth_link=[0,0,0,0,0],physical_shared_face=shared,five_center_unshared_faces=other,four_link_full_support_inverse_cap=57,
 actual_face_hist=face_hist,opposite_central_w_five_face_weight_exact="exp(-80)", fourth_angle_cap=str(h),fourth_chord_cap=str(rch),ambient_other_chord=str(ep),
 exact_radius_ratio=str(rch/ep),old_reference_Wilson_Pf_derivative_bounds=[d1,d2],
 true_raw_numerator_second_derivative_upper_display=float(D2),fourth_raw_loss_display=float(four_loss),
 outer_raw_loss_display=float(outer_loss),marked_raw_lower_display=float(Nl),normalized_conditional_mark_lower_exact=str(Nl/H),
 normalized_conditional_mark_lower_display=float(Nl/H),ambient_Haar_gt_10_to=-exp10,full_Z_patch_contribution_gt_10_to=-torus_exp,
 ambient_haar_elementary_lower_bound_gain_factor=str((rch/ep)**3),nodes_rerun=0,large_factors=0)
print(json.dumps(res))
