from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json,sys
P={}
def ld(f):
 p=Path(f);P[f]=sha256(p.read_bytes()).hexdigest();return json.loads(p.read_text())
def dy(q):s,m,e,_=q;return (-1)**s*F(m)*F(2)**e
def I(j):return tuple(map(dy,j))
def add(l,r):return (l[0]+r[0],l[1]+r[1])
def neg(l):return (-l[1],-l[0])
def dif(l,r):return add(l,neg(r))
def mul(l,r):
 u=[x*y for x in l for y in r];return (min(u),max(u))
def scale(x,q):return mul(x,(F(q),F(q)))
def isum(a):
 s=(F(0),F(0))
 for v in a:s=add(s,v)
 return s
def zero(v):return v[0]<=0<=v[1]
def maxabs(v):return max(map(abs,v))
R=ld('e07_kl_wide_x_sphere_mass_rank_guard.json')
D=ld('e07_kl_wide_x_sphere_mass_real_second.json')
d3=F(D['third_raw_bound']);d4=F(R['fourth_bound']);pad=F(R['wide_opened_cap_pad'])
h=F(1,500000000);radius=F('6.8e-6')
assert F(R['physical_guard_mass'])>=radius and d3<F('.270958793')
O=I(ld('e07_kl_wide_x_r_sphere_true_full_gate.json')['complete_sphere_raw'])
S=I(ld('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
x=ld('e07_kl_wide_x_true_gauss3.json');assert len(x['nodes'])==3 and all(I(v)[0]>0 for v in x['weights'])
W=list(map(I,ld('e07_kl_wide_x_complete_r_radial_rule.json')['weights']))
assert all(x[0]>0 for x in W) and zero(dif(isum(W),(F(1),F(1))))
ks=('a1','a2','a3','c0','c1','c2','c3')
os=('U[r]=(Rc,Rs,0,0)','U[r]=(Rc,0,Rs,0)','U[r]=(Rc,0,0,Rs)',*(f'U[r]=(Rc,rrot,{a}*rrot,{b}*rrot)'for a,b in ((-1,-1),(-1,1),(1,-1),(1,1))))
def assemble(sign):
 tag='sphere_mass2n' if sign>0 else 'sphere_massm2n'
 fp=Path(f'e07_kl_wide_x_{tag}_fourier.py');four=fp.read_text();P[fp.name]=sha256(fp.read_bytes()).hexdigest()
 free=ld(f'e07_kl_wide_x_{tag}_fourier.json');assert len(free['values'])==1296
 assert (('w=4+' if sign>0 else 'w=4-')+'iv.mpf(2)/10**9') in four
 lines=[]
 for k,orient in zip(ks,os):
  v=[]
  for j in range(3):
   n=f'e07_kl_wide_x_{tag}_{k}_{j}'
   u=ld(n+'.json');assert len(u['nodes'])==36
   f=Path(n+'.py');s=f.read_text();P[f.name]=sha256(f.read_bytes()).hexdigest()
   assert orient in s and 'p:pv' in s and 'a=read(t);ww=read(w)/12' in s and f'{tag}_fourier.json' in s and f"['nodes'][{j}]" in s
   v.append(I(u['even']))
  lines.append(isum(mul(w,x)for w,x in zip(W,v)))
 return mul(S,add(scale(isum(lines[:3]),F(2,15)),scale(isum(lines[3:]),F(3,20))))
positive=assemble(1)
pos_ref=I(ld('e07_kl_wide_x_sphere_mass2n_gate.json')['newmass'])
assert zero(dif(positive,pos_ref))
print('independent +h exact dyadic complete 7-line sum',*[float(v)for v in positive])
if '--plus' in sys.argv:sys.exit()
minus=assemble(-1)
C=ld('e07_kl_wide_x_sphere_mass_central_gate.json')
assert zero(dif(minus,I(C['new_negative_mass'])))
e1=d3*h*h/6;e2=d4*h*h/12
D1=add(scale(dif(positive,minus),1/(2*h)),(-e1,e1))
D2=add(scale(dif(add(positive,minus),scale(O,2)),1/h**2),(-e2,e2))
s1=maxabs(D1);s2=maxabs(D2)
one=s1*radius; two=s2*radius**2/2; three=d3*radius**3/6
raw=O[0]-pad-one-two-three
assert raw>0 and C['radii']['6.8e-6']['strict_positive']
fine=radius
while fine+F('1e-9')<=F(R['physical_guard_mass']):
 t=fine+F('1e-9')
 if O[0]-pad-s1*t-s2*t*t/2-d3*t*t*t/6<=0:break
 fine=t
fine_margin=O[0]-pad-s1*fine-s2*fine*fine/2-d3*fine*fine*fine/6
assert len(P)>=48
print('independent mass / genuine derivative upper / costs:',*[float(x)for x in (radius,s1,s2,one,two,three)])
print('strict lower raw and actual repaired ratio',float(raw),float(raw*4900/9))
out=dict(scope='independent exact dyadic replay of native full sphere ±h and Taylor interval, original same m and nonp controls',center='0',physical_target_radius=str(radius),tight_same_bound_grid_radius=str(fine),tight_mass_radius_raw_lower=float(fine_margin),positive_h_exact=str(h),positive_raw=list(map(float,positive)),negative_raw=list(map(float,minus)),source_prime_signed=list(map(float,D1)),source_second_signed=list(map(float,D2)),source_prime_abs=float(s1),source_second_abs=float(s2),budget=dict(pad=float(pad),first=float(one),second=float(two),third=float(three)),opened_raw_lower=float(raw),opened_ratio_lower=float(raw*4900/9),inputs=P)
Path('e07_kl_wide_x_sphere_mass_central_rational_crosscheck.json').write_text(json.dumps(out,indent=2)+'\n')
