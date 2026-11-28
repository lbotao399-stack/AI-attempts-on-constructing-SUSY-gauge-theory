from pathlib import Path
from hashlib import sha256
import itertools,json
from fractions import Fraction as F
from mpmath import iv
iv.dps=55
p0=Path('e07_kl_wide_x_complete_r_radial_rule.py')
outp='e07_kl_wide_x_macro_quiet_radial.json'
src=p0.read_text().replace("F('1e-6'); k=F('96e-6')","F('2.5e-7'); k=F('24e-6')").replace('e07_kl_wide_x_complete_r_radial_rule.json',outp)
exec(src,{})
cat=Path('e07_kl_wide_x_bulk_source_classes.json')
R=json.loads(cat.read_text())['rosters']['quiet']
quiet={ (tuple(s),d) for s,d in R }
srcp=Path('e07_kl_wide_x_sphere_mass4n_a1_0.py')
src=srcp.read_text().split("rd=json.loads")[0].replace('sphere_mass4n_fourier','directed_fourier').replace('eds=(p,r,q,x)','eds=(p,r,q,x,Q)').replace('assert n==32','assert n==40').replace('return pf*g.real','return pf*g.real,pf')
base=(((0,1,0,0),2),((3,1,0,0),2),((5,0,0,0),0),((4,3,2,2),3))
def end(e):
 s,d=e
 return {s,s[:d]+((s[d]+1)%6,)+s[d+1:]}
used=set.union(*(end(e)for e in base),{(0,0,0,0)})
def dist(a,b):return sum(min((x-y)%6,(y-x)%6)for x,y in zip(a,b))
Q=min((g for g in quiet if end(g).isdisjoint(used)),key=lambda g:(min(dist(a,b)for a in end(g)for b in used), g))
v={'Q':Q};exec(src,v)
p,r,q,x=[v[k]for k in ('p','r','q','x')]
neg,cay,read,atom=[v[k]for k in ('neg','cay','read','eval_atom')]
w0=cay('.00000025',3)
plane=json.loads(Path('e07_kl_wide_x_true_gauss3.json').read_text())
rr=json.loads(Path('e07_kl_wide_x_complete_r_radial_rule.json').read_text())
pp=json.loads(Path('e07_kl_wide_x_p_gaussian_one_node.json').read_text())
a=read(plane['nodes'][1]);r0=1-iv.mpf('2e-6')*read(rr['nodes'][1])
pv=(read(pp['p_cos']),read(pp['p_sin']),0,0);rv=(r0,iv.sqrt(1-r0*r0),0,0)
phi=(1+iv.sqrt(5))/2
den=iv.sqrt(1+phi*phi)
def icosa(b):
 return [(b,*(iv.sqrt(1-b*b)*u/den for u in v))for v in [(0,a,d*phi)for a in (-1,1)for d in (-1,1)]+[(d*phi,0,a)for a in (-1,1)for d in (-1,1)]+[(a,d*phi,0)for a in (-1,1)for d in (-1,1)]]
xv=icosa(a)[0]
gu=json.loads(Path(outp).read_text())
N=iv.mpf(0);D=iv.mpf(0); tape=[]
for i,(u,d)in enumerate(zip(gu['nodes'],gu['weights'])):
 b=1-iv.mpf('5e-7')*read(u);wt=read(d)/24
 for j,vv in enumerate(icosa(b)):
  pair=[atom({p:pv,r:rr0,q:w0,x:xv,Q:vv}) for rr0 in (rv,neg(rv))]
  n,d=(sum(z[t]for z in pair)for t in range(2))
  N+=wt*n;D+=wt*d
  tape.append(dict(radial=i,angular=j,pairs=[[a._mpi_ for a in z]for z in pair]))
  print('native quiet joint',Q,i,j,n,d,flush=True)
print('aggregate genuine .001 q quiet fibre same denominator',N,D,N/D,flush=True)
v=dict(scope='physical quiet chord .001 exact signed AP m0 Haar fibre, p at old actual Gaussian node, r at actual second radial node and paired axial orientation, x actual Gaussian angular/radial node, w actual true center, all other field links I; no full p/r/x or outer ambient extrapolation',quiet=Q,rawN=N._mpi_,rawD=D._mpi_,ratio=(N/D)._mpi_,tape=tape,pins={str(s):sha256(Path(s).read_bytes()).hexdigest()for s in (p0,srcp,cat,outp,'e07_kl_wide_x_directed_fourier.json','e07_kl_wide_x_true_gauss3.json','e07_kl_wide_x_complete_r_radial_rule.json','e07_kl_wide_x_p_gaussian_one_node.json')})
Path('e07_kl_wide_x_macro_quiet_joint.json').write_text(json.dumps(v,indent=2)+'\n')
