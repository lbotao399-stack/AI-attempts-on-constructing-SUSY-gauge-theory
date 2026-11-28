from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json,sys
h=F(1,41472);R=F('.2');M=F(18)
C=F('1.7');J=F('2.22');Y=F('.00060');P=F('1.024')
p0=F('.0009');p1=F('.00099');pl=F('.00091')
sin=lambda z:2*z/(1+z*z)
cos=lambda z:(1-z*z)/(1+z*z)
a=lambda z:sin(z)**2*cos(z)
# Authentic only-one-read B0 p, and no p in C; all exceptional endpoints
# on the 4 named links are physically disjoint, including p/r/q.
N=Path('e07_kl_wide_x_last63_native.py');S={}
exec(N.read_text().split('# New chord radii')[0],S)
p,r,q,x=(S[k]for k in ('p','r','q','x'))
ends=set()
for y,j in (p,r,q,x):
 z=y[:j]+((y[j]+1)%6,)+y[j+1:]
 assert y not in ends and z not in ends
 ends.update((y,z))
assert sum(c.get(p,0)for c in S['B'])==1 and not S['H'].get(p)
assert all(sum(d.get(v,0)for d in S['B'])==0 for v in (r,q,x))
# Global resolvent constants valid at original full-mass and p range:
# p/r/q disjoint supports, combine three strong perturbations by max.
assert F('.003961')+h+F('4e-8')<F('.0073')
# Physical centered Gaussian rules and original node windows at p0.
Y0=F('.00054')/(1-F(12)*h)
A0=F('1.100001'); assert sin(p1)/sin(p0)<A0
D=F('.00036'); dw=F('2.001e-6')
assert 4*(p1-p0)==D
assert A0*(1+J*(D+dw))*Y0<Y
assert A0*F('3e-8')+2*C*J*(D+dw)*A0*Y0<F('2e-6')
lp=4*J*D/(1-J*D)+4*J*dw/(1-J*dw)
assert F('1.02')/(1-lp)<P
# Uniform true w transport (same native parity and all transverse angles).
gp=2*C*Y*(J*2);gpp=2*C*Y*(J*4+2*(J*2)**2)
l1=4*J*2;l2=4*(J*4+(J*2)**2)
curv=P*(gpp+2*l1*gp+(l2+l1*l1)*F('2e-6'))
rad=curv*F('5.000003e-7')*F('2e-13')
delta=F('4e-17')
dg=2*C*Y*J*delta/(1-J*delta)
lp=4*J*delta/(1-J*delta)
op=P*(dg+lp*(F('2e-6')+dg)/(1-lp))
wpad=rad+op
assert wpad<F('2.4e-19')
# Last 62 caps use same all-angle source magnitudes; only p is now
# exactly integrated radially after all conditional estimates.
d=F('4e-13')
Lall=[e for k in S['X'] if k not in ('quiet','bulk_clover') for e in S['X'][k] if e!=p]
assert len(Lall)==62
Hp=sum(S['terms'](v)[-1]for v in Lall)
lw=sum(8*sum(len(S['tags'](v)&s)for s in S['W']) for v in Lall)
last=Hp/(1-2*lw*d)*F(3,10)*d*d/(1-d*d/4)
assert last<F('6.23e-19')
# Uniform tiny real move factor and same mass P_free at true full x.
nx=F('.297')+h*F('.115')/(1-2*h)
ds=(F('.003961'),F('.003601'),F('1.001e-6'))
ell=sum(12*v/(1-3*v) for v in ds)+7776*3*F('4e-8')/(1-3*F('4e-8'))
assert (1+2*nx)**4/(1-ell)<8
# Other p endpoint: genuine complex holomorphic rank/trace majorant.
G=F(3)/(1-3*R)
xnorm=F('.297')+R*F('.115')/(1-2*R)
rest=sum(4*G*v/(1-G*v)for v in ds)
Pcomplex=(1+2*xnorm)**4/(1-rest)
assert Pcomplex*2*F(50)*G*F('.002')<M
rem=M*(h/(R-h))**5*F(9,64)
A=Path('e07_kl_wide_x_mass_full_target_gate.json')
d0=json.loads(A.read_text())
old=F(d0['full_analytic_upper'])-F(d0['all_axis_pads'])
# Polynomial interpolation of F/sin²θ cosθ is convex in cos² θ.
# For p in [p0,p1], a(p) is monotone growing and a(p0)/a(p1)>.826.
assert a(p0)/a(p1)>F('.826')
quiet=Path('e07_kl_wide_x_quiet_broadp.json');bulk=Path('e07_kl_wide_x_bulk_clover_broadp.json')
assert F(str(json.loads(quiet.read_text())['pad']))<F('2.180856e-18')
assert F(str(json.loads(bulk.read_text())['bulk_averaged_pad']))<F('2.856497e-18')
pads=wpad+last+F('2.180856e-18')+F('2.856497e-18')
print('real pads, complex remainder',*[float(t)for t in (wpad,last,pads,rem)])
if '--a-priori' in sys.argv:sys.exit()
def decode(v):
 s,m,e,_=v;return (-1)**s*F(m)*F(2)**e
u=list(map(F,('-1','-1/2','0','1/2','1')))
V=[];pins={}
for i in range(5):
 k=Path(f'e07_kl_wide_x_directed_cofactor_radp_{i}.json')
 d=json.loads(k.read_text());assert d['scope'].endswith(f'm-index {i}; complete x') and len(d['nodes'])==72
 l,r=map(decode,d['even']);assert 0<=r-l<F('1e-40')
 V.append((l,r));pins[k.name]=sha256(k.read_bytes()).hexdigest()
co=[[F(0),F(0)]for _ in range(5)]
for k,(v,(l,r)) in enumerate(zip(u,V)):
 p=[F(1)]
 for j,w in enumerate(u):
  if j==k:continue
  q=[F(0)]*(len(p)+1)
  for i,t in enumerate(p):q[i]-=w*t/(v-w);q[i+1]+=t/(v-w)
  p=q
 for j,t in enumerate(p):
  co[j][0]+=min(t*l,t*r);co[j][1]+=max(t*l,t*r)
p1upper=co[0][1]+sum(max(abs(x)for x in k)for k in co[1:])+rem
assert p1upper<0
join=max(old,F('.826')*p1upper)
top=join+pads
ratio=F(4900,9)*top
assert top<F('-1.6e-18') and ratio<F('-8e-16')
# Genuine gauge-invariant p modulus outside old angular lift:
# unweighted Haar p radial integral divided by original short Haar slab.
theta_width=2*(p1-pl)/(1+p1**2)
old_half=F('4e-13')
v=theta_width*sin(pl)**2/(2*old_half*(sin(p0)+old_half)**2)
# Uniform p Wilson/Pf density actual same-law comparison to p0.
lam=4*F(3)*D/(1-F(3)*D)+48*2*(p1-p0)
assert v*(1-2*lam)>F('1.9e8')
p=Path('e07_kl_wide_x_genuine_p_radial_gate.json')
p.write_text(json.dumps(dict(scope='gauge-inequivalent p radial [.00091,.00099] Cayley, actual whole mass, all other verified geometry unchanged',p1_full_mass_upper=str(p1upper),both_endpoint_continuum_upper=str(join),all_transport_pad=str(pads),matched_raw_upper=str(top),same_law_repaired_ratio_upper=str(ratio),physical_denominator_lower_gain=190000000,inputs=pins),indent=2)+'\n')
print('five new p1 m upper endpoints',*[float(v[1])for v in V])
print('frozen p interval upper',float(join),'opened all angles/mass/p radial upper',float(top),'repaired ratio',float(ratio))
