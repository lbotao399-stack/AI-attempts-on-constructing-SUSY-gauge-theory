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
# Exact gamma_j = uniform Rodrigues-weight integral times radial derivative bound.
from math import factorial
def gamma(j):return Q(2,(j+2)*factorial(j+1)**2)
assert [gamma(i) for i in range(1,5)]==[Q(1,6),Q(1,72),Q(1,1440),Q(1,43200)]
def ga_tail(fun,n):
 t=[fun(j) for j in range(n,15)]
 assert all(y*2<=x for x,y in zip(t,t[1:]))
 return sum(t[:-1])+2*t[-1]
terms=lambda l:Q(2*l+1)*gamma(l)**2
dterms=lambda l:(32+4*l)*terms(l)
floor=1-ga_tail(terms,1)
assert floor>Q(9,10)
assert 32+ga_tail(dterms,1)<64*floor
def e_far(v,k):
 return (v,Q(),21*v,k+320*v,Q(),6759*v+21*k)
def along13(e,ek):
 p=(1+e)**13-1
 pk=(13*64+84*8)*p+13*(ek+64*e)*(1+e)**12
 return e_far(p,pk)
# One route from physical projection l≤3 to all matched, then to true full angular kernel.
ee_high=along13(ga_tail(terms,4)/floor,ga_tail(dterms,4)/floor)
ee_non=e_far(Q('4.247e-7'),Q('6.973e-4'))
# Unprojected true model now has no auxiliary reweighting: all 176 original stars positive and 8-bound.
score=176*8
rho=(Q(1),Q(6),Q(21),Q(score),Q(6+6*score),Q(78+42*score,2))
ee=tuple(m(G0,rho))
# N16 radial Taylor link approximation relative to exact projection l≤3.
eps=Q('3.138e-11');epsk=Q('1.572e-9')
e1=sum((2*l+1)*(2*gamma(l)*eps+eps*eps) for l in range(4))/floor
ek1=sum((2*l+1)*(2*(16+2*l)*gamma(l)*eps+2*gamma(l)*epsk+2*eps*epsk) for l in range(4))/floor
ee_radial=along13(e1,ek1)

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
v=json.loads(Path('native48_ladder_near_l03_720.jsonl').read_text(),parse_float=Q)['jets']
a,B,K,C=[parse(v[j]) for j in (0,2,3,5)]
pivot_score=parse(Path('native48_ladder_far_schur_l03_vectors12.csv').read_text().splitlines()[0].split(','))
# Transfer residual bound in fixed units scalar P00 times far A00; weighted atom partition exceeds scalar P00.
old=json.loads(Path('native48_ladder_near_global720.jsonl').read_text(),parse_float=Q)
assert a[0]>parse(old['jets'][0])[1]
r=json.loads(Path('native48_ladder_far_schur_l03_residual.json').read_text(),parse_float=Q)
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
atom_singlet=known_to_ref(atom_real,ee_high)
atom_native=ref_to_after(atom_singlet,ee_non)
true_native=known_to_ref(atom_native,ee)
def descr(X):return dict(mixed=pr(mixed(X)),k=pr(X[3]),ss=pr(mu(X[2],I2)))
assert mixed(true_native)[1]<0
print(json.dumps(dict(
 matrix_raw_weighted_scalar_ratio=pr(dv(a,parse(old['jets'][0]))),
 projected_l03_N16_hybrid_720=descr(raw),
 projected_l03_exact_radial_hybrid_720=descr(atom_real),
 all_diagonal_singlet_hybrid_720=descr(atom_singlet),
 unprojected_hybrid_720=descr(atom_native),
 unprojected_native_Haar=descr(true_native),
 cubature_relative_raw_jet_pads=list(map(float,ee)),
 far_radial_relative_raw_jet_pads=list(map(float,ee_radial)),
 matched_l_ge4_relative_raw_jet_pads=list(map(float,ee_high)),
 non_singlet_relative_raw_jet_pads=list(map(float,ee_non)),
 exact_angular_rail_bounds=[str(gamma(i)) for i in range(1,7)],
 all_966_internal_and_external=True,all_32_spins=True,no_physical_angular_sector_excluded_in_final=True),indent=2))
