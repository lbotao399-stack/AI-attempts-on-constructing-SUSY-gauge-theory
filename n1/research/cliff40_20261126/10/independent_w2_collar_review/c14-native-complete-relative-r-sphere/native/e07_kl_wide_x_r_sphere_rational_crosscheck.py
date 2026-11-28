from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json,sys
files={}
def get(p):
 p=Path(p);files[p.name]=sha256(p.read_bytes()).hexdigest();return json.loads(p.read_bytes())
def pt(v):
 s,m,e,_=v;return (-1)**s*F(m)*F(2)**e
def IV(z):return tuple(map(pt,z))
def shift(x,y):return (x[0]+y[0],x[1]+y[1])
def dif(x,y):return (x[0]-y[1],x[1]-y[0])
def mul(x,y):
 u=[a*b for a in x for b in y];return (min(u),max(u))
def rec(x):assert x[0]>0;return (1/x[1],1/x[0])
def rat(x,q):return mul(x,(F(q),F(q)))
def add(xs):
 y=(F(0),F(0))
 for x in xs:y=shift(y,x)
 return y
def encl0(x):return x[0]<=0<=x[1]
val=get('e07_kl_wide_x_complete_r_radial_rule.json')
w=list(map(IV,val['weights']))
assert all(x[0]>0 for x in w) and encl0(dif(add(w),(F(1),F(1))))
bits=get('e07_kl_wide_x_p_gaussian_one_node.json')
c,s,p=map(lambda k:IV(bits[k]),('p_cos','p_sin','multiplier'))
A,AX=map(lambda k:IV(val[k]),('p_a','p_ax'))
assert encl0(dif(shift(mul(c,c),mul(s,s)),(F(1),F(1))))
assert encl0(dif(mul(c,c),mul(AX,rec(A))))
assert encl0(dif(mul(p,mul(mul(s,s),c)),A))
L=[(1,a,b) for a,b in product((-1,1),repeat=2)]
for j,x in enumerate(L):
 align=(-x[0],-x[1],x[2]);img=tuple(-a for a in align)
 assert L.index(img)==(j^1)
def mean(kind):
 rows=[]
 for j in range(3):
  D=get(f'e07_kl_wide_x_directed_cofactor_fullr_{kind}_{j}.json')
  assert len(D['nodes'])==72
  ph=Path(f'e07_kl_wide_x_directed_cofactor_fullr_{kind}_{j}.py')
  ss=ph.read_text()
  if kind=='color2':need='U[r]=(Rc,0,Rs,0)'
  else:
   _,aa,bb=L[int(kind[-1])]
   need=f'U[r]=(Rc,rrot,{aa}*rrot,{bb}*rrot)'
  assert need in ss and 'p:pv' in ss and f"['nodes'][{j}]" in ss
  files[ph.name]=sha256(ph.read_bytes()).hexdigest()
  rows.append(IV(D['even']))
 return add(mul(s,t)for s,t in zip(w,rows))
axis=add([IV(get('e07_kl_wide_x_complete_pr_radial_gate.json')['complete_radial_frozen']),
 mul(p,mean('color2')),IV(get('e07_kl_wide_x_transverse_r_radial_gate.json')['color3'])])
orb01=rat(mul(p,add(mean(f'cube{k}')for k in (0,1))),F(3,20))
piece=shift(rat(axis,F(2,15)),orb01)
print('exact Fraction known positive 0.7 cubature weighted contribution',tuple(map(float,piece)))
if '--partial' in sys.argv:sys.exit()
orb23=rat(mul(p,add(mean(f'cube{k}')for k in (2,3))),F(3,20))
total=shift(piece,orb23)
ref=IV(get('e07_kl_wide_x_r_sphere_true_full_gate.json')['complete_sphere_raw'])
assert encl0(dif(total,ref))
D=get('e07_kl_wide_x_r_sphere_open_after_full_gate.json')
out={}
for name,U in D['result'].items():
 h=F(U['pad'])
 expect=(total[0]-h,total[1]+h)
 if U['status']=='strict positive':
  assert expect[0]>0
  assert IV(U['raw_lower'])[0]>0
 elif U['status']=='strict negative':
  assert expect[1]<0
  assert IV(U['raw_upper'])[1]<0
 out[name]=tuple(map(float,expect))
# Independently quantify a further true denominator comparison: all
# relative r directions vs old two tiny cones, at fixed r magnitude,
# p,w,x and identical all other controls.
J=2+F('.115')*2/(1-2*F('.297'));rest=F('.004002')+F('4e-8')
loc=F('.297')+F('.124')**2*2/(1-2*F('.297'))+J**2*rest/(1-J*rest)
assert loc<F('.41')
ds=F('.008002')
rlog=4*F('.41')*ds/(1-F('.41')*ds)+48*F('.004002')*F('7.2e-9')
assert rlog<F('.014')
gain=(1-2*rlog)/(F('1e-14')**2/2)
assert gain>F('1.94e28')
res=dict(actual_original_full_angle_D_gain_over_old_two_cones_lower=float(gain),scope='independent exact dyadic-rational replay of full m0 W-prime p/r true radial and full relative r sphere signed assembly and opened pad; no global claim',cubature_orbit_partitions=[[0,1],[2,3]],sphere_raw=[float(x)for x in total],cube23_weighted=[float(x)for x in orb23],opened=out,inputs=files)
Path('e07_kl_wide_x_r_sphere_rational_crosscheck.json').write_text(json.dumps(res,indent=2)+'\n')
print(res)
