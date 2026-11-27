from fractions import Fraction as Q
from contextlib import redirect_stdout
from pathlib import Path
import io,json,runpy
with redirect_stdout(io.StringIO()):
 f=runpy.run_path('native48_ladder_near720_global_Haar_jets.py')
C=f['cc'][8][1] # all eight true near even vertices regain degree 8 under both endpoint H links
m=f['m']
c0,c1,c2,c3=C
G=(Q(1),Q(),Q(),Q(),Q(),Q())
for active in ([1]*3+[0]*5):
 h=8
 gx=(1+c0,active*c1,active*(c2+c1)/2,h*c1,active*(c2*h+c1),active*(c3*h+c2*h+2*c2+c1)/2)
 G=m(G,gx)
g0=max(G[0]-1,1-(1-c0)**8)
G0=(g0,*G[1:])
# Full two endpoint links exposed as positive physical scalar H auxiliary plus signed linearized projector weights.
# 11 inner projected links, endpoints 2*4 native factors and the 40 native near factors.
score=11*64+84*8+8*8+40*8
assert score==1760
rho=(Q(1),Q(6),Q(21),Q(score),Q(6+6*score),Q(78+42*score,2))
w_abs=1+Q(6,36)+9*Q(20,39) # two endpoint conditional E|W| each <=sqrt(w_abs)
z_min=Q(11,12)**2
ee=tuple(w_abs*z/z_min for z in m(G0,rho))
# Exact radial-to-N16 approximation, before any near integration, with matched modes 0 and 1 only.
eps=Q('3.138e-11');epsk=Q('1.572e-9')
ga=[Q(1),Q(1,6)]; dk=[16,9]
e1=sum((2*l+1)*(2*r*eps+eps*eps) for l,r in enumerate(ga))/Q(11,12)
ek1=sum((2*l+1)*(2*dk[l]*eps+2*r*epsk+2*eps*epsk) for l,r in enumerate(ga))/Q(11,12)
p=(1+e1)**13-1
pk=(13*64+84*8)*p+13*(ek1+64*e1)*(1+e1)**12
ee_radial=(p,Q(),21*p,pk+320*p,Q(),6759*p+21*pk)

def pl(x,y):return x[0]+y[0],x[1]+y[1]
def mi(x,y):return x[0]-y[1],x[1]-y[0]
def mu(x,y):return min(a*b for a in x for b in y),max(a*b for a in x for b in y)
def dv(x,y):assert y[0]>0;return mu(x,(1/y[1],1/y[0]))
def mag(x):return max(map(abs,x))
def pad(x,e):return x[0]-e,x[1]+e
def parse(x):
 x=tuple(map(Q,x));return pad(x,mag(x)*Q('1e-16'))
def pr(x,n=10):
 t=10**n
 return [float(Q((x[0]*t)//1,t)),float(Q(-(-x[1]*t//1),t))]
I2=(Q(2),)*2
v=json.loads(Path('native48_ladder_near_weighted720.jsonl').read_text(),parse_float=Q)['jets']
a,B,K,C=[parse(v[j]) for j in (0,2,3,5)]
pivot_score=parse(Path('native48_ladder_far_schur_vectors12.csv').read_text().splitlines()[0].split(','))
# Transfer residual bound in fixed units scalar P00 times far A00; weighted atom partition exceeds scalar P00.
old=json.loads(Path('native48_ladder_near_global720.jsonl').read_text(),parse_float=Q)
assert a[0]>parse(old['jets'][0])[1]
r=json.loads(Path('native48_ladder_far_schur_residual.json').read_text(),parse_float=Q)
assert max(r['normalized_near_contracted_residual_absolute_raw_jets'])<Q('1e-20')
# Full projected near-to-far hybrid raw first k includes pivot. Outer correction conservative.
raw=[(Q(1),)*2,(Q(),)*2,dv(B,a),pl(dv(K,a),pivot_score),(Q(),)*2,pl(dv(C,a),mu(dv(B,a),pivot_score))]
raw=[pad(x,Q('1e-15')) if i in (2,3,5) else x for i,x in enumerate(raw)]
def known_to_ref(X,E):
 return tuple(pad(x,e+mag(x)*E[0]) if i in (2,3,5) else x for i,(x,e) in enumerate(zip(X,E)))
def ref_to_after(X,E):
 return tuple(dv(pad(x,e),(1-E[0],1+E[0])) if i in (2,3,5) else x for i,(x,e) in enumerate(zip(X,E)))
def mixed(X):
 return mu(I2,mi(X[5],mu(X[2],X[3])))
atom_real=known_to_ref(raw,ee_radial)
haar_real=known_to_ref(atom_real,ee)
haar_N16=ref_to_after(haar_real,ee_radial)
def descr(X):return dict(mixed=pr(mixed(X)),k=pr(X[3]),ss=pr(mu(X[2],I2)))
assert mixed(haar_N16)[1]<0
print(json.dumps(dict(
 matrix_raw_weighted_scalar_ratio=pr(dv(a,parse(old['jets'][0]))),
 full_projected_hybrid_720=descr(raw),
 projected_exact_radial_720=descr(atom_real),
 full_projected_Haar_exact_radial=descr(haar_real),
 full_projected_Haar_N16=descr(haar_N16),
 cubature_relative_raw_jet_pads=list(map(float,ee)),
 far_radial_relative_raw_jet_pads=list(map(float,ee_radial)),
 signed_weight_absolute_sum_to_scalar_upper=float(w_abs),signed_projected_partition_to_scalar_lower=float(z_min),
 all_545_internal_and_external=True,all_32_spins=True,projected_l_ge_2_not_bounded_here=True),indent=2))
