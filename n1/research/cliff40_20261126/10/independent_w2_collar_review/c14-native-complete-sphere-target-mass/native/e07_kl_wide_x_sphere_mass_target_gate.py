from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json,sys
sha={}
def ld(k):
 p=Path(k);sha[k]=sha256(p.read_bytes()).hexdigest();return json.loads(p.read_text())
def exact(d):
 s,m,e,_=d;return (-1)**s*F(m)*F(2)**e
def IV(d):return tuple(map(exact,d))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):
 v=[x*y for x in a for y in b];return (min(v),max(v))
def scal(a,b):return mul(a,(F(b),F(b)))
def isum(l):
 o=(F(0),F(0))
 for v in l:o=add(o,v)
 return o
def ab(a):return max(map(abs,a))
mass=F(1,41472);h=F('2e-9');U=mass/h
real=ld('e07_kl_wide_x_sphere_mass_target_real_guard.json')
assert F(real['physical_guard_mass'])==mass
M=F(real['complex_F_upper']);R=F(real['complex_disk'])
rem=M*((mass+2*h)/(R-mass))**5
assert rem<F('2e-22')
p=Path('e07_kl_wide_x_sphere_mass_target_open_pad.py');sha[p.name]=sha256(p.read_bytes()).hexdigest()
q={};old=sys.argv;sys.argv=[p.name,'--wide-quiet'];exec(p.read_text(),q);sys.argv=old
pad=q['rough'];assert pad<F('1.935e-17')
f0=IV(ld('e07_kl_wide_x_r_sphere_true_full_gate.json')['complete_sphere_raw'])
P=IV(ld('e07_kl_wide_x_sphere_mass2n_gate.json')['newmass'])
N=IV(ld('e07_kl_wide_x_sphere_mass_central_gate.json')['new_negative_mass'])
points=list(map(F,[-2,-1,0,1,2]))
L=[]
for i,v in enumerate(points):
 z=[F(1)]
 for j,w in enumerate(points):
  if i==j:continue
  q=[F(0)]*(len(z)+1)
  for k,c in enumerate(z):q[k]-=w*c/(v-w);q[k+1]+=c/(v-w)
  z=q
 L.append(z)
gain=sum(sum(abs(c)*U**k for k,c in enumerate(z))for z in L)
budget=f0[0]-pad-rem
assert budget>F('1.52e-17')
print('full-domain exact fifth remainder',float(rem),'opening pad',float(pad))
print('possible variation budget in frozen common raw before other coefficients',float(budget),'receipt amp',float(gain))
print('receipt tolerance if all budget were numerical',float(budget/gain),'relative',float((budget/gain)/f0[0]))
if '--early' in sys.argv:sys.exit()
star=IV(ld('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
Wr=list(map(IV,ld('e07_kl_wide_x_complete_r_radial_rule.json')['weights']))
xx=ld('e07_kl_wide_x_true_gauss3.json');assert len(xx['nodes'])==3
dirs=('a1','a2','a3','c0','c1','c2','c3')
ori=('U[r]=(Rc,Rs,0,0)','U[r]=(Rc,0,Rs,0)','U[r]=(Rc,0,0,Rs)',*(f'U[r]=(Rc,rrot,{a}*rrot,{b}*rrot)'for a,b in ((-1,-1),(-1,1),(1,-1),(1,1))))
def fn(tag,sg):
 s=Path(f'e07_kl_wide_x_sphere_{tag}_fourier.py')
 sha[s.name]=sha256(s.read_bytes()).hexdigest()
 assert f'w=4{sg}iv.mpf(4)/10**9' in s.read_text()
 assert len(ld(f'e07_kl_wide_x_sphere_{tag}_fourier.json')['values'])==1296
 agg=[]
 for axis,rs in zip(dirs,ori):
  vals=[]
  for j in range(3):
   name=f'e07_kl_wide_x_sphere_{tag}_{axis}_{j}'
   d=ld(name+'.json')
   assert len(d['nodes'])==36 and f'm={"" if sg=="+" else "-"}4e-9, r={axis}' in d['scope']
   p=Path(name+'.py');sha[p.name]=sha256(p.read_bytes()).hexdigest()
   txt=p.read_text()
   assert 'p:pv' in txt and rs in txt and f"sphere_{tag}_fourier.json" in txt and f"['nodes'][{j}]" in txt
   e=IV(d['even']); assert 0<=e[1]-e[0]<F('1e-37')
   vals.append(e)
  agg.append(isum(mul(w,v)for w,v in zip(Wr,vals)))
 return mul(star,add(scal(isum(agg[:3]),F(2,15)),scal(isum(agg[3:]),F(3,20))))
neg=fn('massm4n','-');pos=fn('mass4n','+')
V=[neg,N,f0,P,pos]
coef=[isum(scal(V[i],L[i][j])for i in range(5))for j in range(5)]
variation=[ab(coef[k])*U**k for k in range(1,5)]
frozen=coef[0][0]-sum(variation)-rem
opened=frozen-pad
assert opened>F('1e-17')
def fmt(q):return float(q)
print('true mass envelopes F(-4e-9),F(+4e-9)',[fmt(v)for v in neg],[fmt(v)for v in pos])
print('term by term physical full interval charges',[fmt(x)for x in variation])
print('opened strict raw lower',fmt(opened),'repaired same law ratio lower',fmt(opened*4900/9))
v=dict(scope='actual complete p/r/x sphere and unchanged named wide nonp support at whole original |m|<=1/41472; exact dyadic interval Lagrange; no ambient inference',
 mass_radius=str(mass),opened_pad=str(pad),complex_fifth_remainder=str(rem),
 mass_nodes=[str(h*z)for z in points],native_raw_intervals=[[str(x)for x in z]for z in V],normalized_lagrange_intervals=[[str(x)for x in z]for z in coef],physical_radius_poly_charges=[str(x)for x in variation],complete_frozen_lower=str(frozen),true_opened_raw_lower=str(opened),true_same_law_ratio_lower=str(opened*4900/9),raw_input_provenance_sha=sha)
Path('e07_kl_wide_x_sphere_mass_target_gate.json').write_text(json.dumps(v,indent=2)+'\n')
