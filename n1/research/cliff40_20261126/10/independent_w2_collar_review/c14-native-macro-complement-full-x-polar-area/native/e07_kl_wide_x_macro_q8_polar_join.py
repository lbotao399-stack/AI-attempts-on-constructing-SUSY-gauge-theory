from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from mpmath import iv
import json
iv.dps=65
def val(n):return json.loads(Path(n).read_text())
def rd(v):return iv.make_mpf(tuple(tuple(z)for z in v))
def q(n):n=F(n);return iv.mpf(n.numerator)/n.denominator
rr=list(map(rd,val('e07_kl_wide_x_complete_r_radial_rule.json')['weights']))
p=rd(val('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
t=rd(val('e07_kl_wide_x_macro_quiet_receiver.json')['wilson_cap_over_full'])
ell=q(val('e07_kl_wide_x_macro_q8_trueD.json')['pstar_log_ratio_upper'])
sha={}
def pull(n,az=None,pol=None):
 f=Path(n); sha[n]=sha256(f.read_bytes()).hexdigest()
 d=val(n);R=d['receipts'];assert len(R)==6
 assert {(r['r'],r['sign'])for r in R}=={(i,j)for i in range(3)for j in (-1,1)}
 if az is not None:assert d['xradial']==1 and d['xaz']==az
 if pol is not None:assert d['xpolar']==pol
 out=tuple(sum(rr[r['r']]/2*(rd(r[k])-t*rd(r['cap'+k]))for r in R)for k in ('N','D'))
 assert out[1].a>0
 return out
def eq(i):return pull(f'e07_kl_wide_x_macro_q8_pr_equator{i}.json',i)
def pole(i):return pull(f'e07_kl_wide_x_macro_q8_pr_x{i:+d}.json')
def load(z,j):return pull(f'e07_kl_wide_x_macro_q8_pr_polar{z:+d}_{j}.json',j,z)
def mean(rows):
 return (p*sum(v[0]for v in rows)/len(rows),sum(v[1]for v in rows)/len(rows))
u=[eq(i)for i in range(10)]
pv={z:[load(z,i)for i in range(6)]for z in (-1,1)}
# Full S^2 independent direct nested rule, 6 exact azimuthal and 3
# Legendre z nodes. Pstar p parity imposed on these full orbits.
means=[mean(pv[-1]),mean(u[:6]),mean(pv[1])]
# Independently validate the actual tensor node rule on all 56
# real directional monomials of degree <=5 against normalized Haar.
def dfac(n):
 z=1
 for i in range(n,0,-2):z*=i
 return z
cos=(1,q('1/2'),q('-1/2'),-1,q('-1/2'),q('1/2'))
sin=(0,iv.sqrt(3)/2,iv.sqrt(3)/2,0,-iv.sqrt(3)/2,-iv.sqrt(3)/2)
weight=(q('5/18'),q('4/9'),q('5/18'))
rules=[(w/6,iv.sqrt(1-z*z)*c,iv.sqrt(1-z*z)*s,z)for z,w in zip((-iv.sqrt(q('3/5')),q(0),iv.sqrt(q('3/5'))),weight)for c,s in zip(cos,sin)]
for i in range(6):
 for j in range(6-i):
  for k in range(6-i-j):
   target=F(0) if i%2 or j%2 or k%2 else F(dfac(i-1)*dfac(j-1)*dfac(k-1),dfac(i+j+k+1))
   interval=sum(w*(x**i if i else 1)*(y**j if j else 1)*(z**k if k else 1)for w,x,y,z in rules)
   ref=q(target);assert interval.a<=ref.b and ref.a<=interval.b
direct=[sum(q(w)*v[j]for w,v in zip(('5/18','4/9','5/18'),means))for j in range(2)]
# Matched sign flip octants projected exactly (not pointwise symmetry).
# Work in s=n1^2 and u=n3^2. All monomials odd in any component
# disappear; no higher than quadratic remains.
C=[
 (0,0,mean([u[i]for i in (7,9)])),
 (1,0,mean([u[i]for i in (0,3)])),
 ('1/4',0,mean([u[i]for i in (1,2,4,5)])),
 (0,1,mean([pole(i)for i in (-1,1)])),
 ('2/5','3/5',mean([pv[z][j]for z in (-1,1)for j in (0,3)])),
 ('1/10','3/5',mean([pv[z][j]for z in (-1,1)for j in (1,2,4,5)])),
]
def row(s,u):
 s,u=map(q,(s,u))
 return [1,s,u,s*s,s*u,u*u]
X=iv.matrix([row(s,u)for s,u,_ in C])
P=[iv.lu_solve(X,iv.matrix([v[i]for _,_,v in C]))for i in range(2)]
def moments(a,b):
 # Coordinate z=n1 (use |n1| with unit positive density). The
 # other two coordinates are a UNIFORM circle of radius sqrt(1-z^2),
 # so exact original Haar moments, before any Wilson/Pf weighting.
 a,b=F(a),F(b)
 L=[(b**(2*k+1)-a**(2*k+1))/(2*k+1)for k in range(3)]
 m0,m2,m4=L
 return list(map(q,[m0,m2,(m0-m2)/2,m4,(m2-m4)/2,F(3,8)*(m0-2*m2+m4)]))
def raw(a,b):return [sum(x*y for x,y in zip(v,moments(a,b)))for v in P]
all2=raw(0,1)
assert all(a.a<=b.b and b.a<=a.b for a,b in zip(all2,direct))
def D(e):
 return (e*(1-ell)).a,(e/(1-ell)).b
scope=[('positive_band',F(0),F(5,6)),('unresolved_gap',F(5,6),F(6,7)),('negative_caps',F(6,7),F(1))]
def projection(s0,s1):
 # all t in [0,1] is a valid (slightly enlarged) box over the simplex;
 # isolate nearly axial principal terms to keep dependency small.
 A,B,C,X,Y,Z=P[0]
 I=iv.mpf([q(s0).a,q(s1).b])
 e=sum(abs(h).b for h in (C,X,Y,Z))
 return A+B*I+iv.mpf([-e,e])
own_pos=projection(0,F(25,36))
own_neg=projection(F(36,49),1)
print('orthant-averaged pointwise sign enclosures, not individual angles',own_pos,own_neg)
DT=D(all2[1]); out={}
for label,a,b in scope:
 n,d=raw(a,b); low,high=D(d);assert low>0
 v=4900*n/high
 common=4900*n/DT[1]
 signbound=(common.a if n.a>0 else common.b if n.b<0 else None)
 if label=='positive_band':assert n.a>0
 if label=='negative_caps':assert n.b<0
 print(label,'|n1| bounds',a,b,'N',n,'true D',[low,high],'share lower',(low/DT[1]).a,'ordered repaired sector bound',v.a if n.a>0 else v.b if n.b<0 else None,'ordered contribution with common whole-sphere D',signbound)
 out[label]=dict(abs_n1=[str(a),str(b)],original_common_raw=n._mpi_,D=[low._mpi_,high._mpi_],original_D_fraction_lower=(low/DT[1]).a._mpi_,signed_repaired_over_common_D=None if signbound is None else signbound._mpi_,ordered_repaired=(v.a if n.a>0 else v.b)._mpi_ if n.a>0 or n.b<0 else None)
assert all2[0].a>0 and DT[0]>0
print('COMPLETE polar native raw',all2[0],'actual D',DT,'ratio lower',(4900*all2[0]/DT[1]).a)
print('joined orthant-even exact cofactor coefficients',list(P[0]))
v=dict(scope='true complete x angular 2D Haar at fixed middle x radial, original axial p/r each full radial, quiet Q outside chord .001, beta8 AP bare m0 and fixed w other external fields; no full lattice or different x radius',raw=all2[0]._mpi_,D=[u._mpi_ for u in DT],repair_lower=(4900*all2[0]/DT[1]).a._mpi_,sectors=out,orthant_range_on_pos=own_pos._mpi_,orthant_range_on_neg=own_neg._mpi_,exact_squared_component_polys=[[z._mpi_ for z in c]for c in P],input_pins=sha)
Path('e07_kl_wide_x_macro_q8_polar_join.json').write_text(json.dumps(v,indent=2)+'\n')
