from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from mpmath import iv
import json
iv.dps=65
p=Path('e07_kl_wide_x_macro_q8_polar_join.json')
z=json.loads(p.read_text())
rd=lambda v:iv.make_mpf(tuple(tuple(u)for u in v))
N,D=[list(map(rd,v))for v in z['exact_squared_component_polys']]
l=F(json.loads(Path('e07_kl_wide_x_macro_q8_trueD.json').read_text())['pstar_log_ratio_upper'])
lo0,hi0=map(rd,z['D'])
def Q(n):n=F(n);return iv.mpf(n.numerator)/n.denominator
L,H=F('.835249970'),F('.835249973')
def rr(a,b):return iv.mpf([Q(a*a).a,Q(b*b).b])
def box(a,b):
 A,B,*R=N;e=sum(abs(t).b for t in R);return A+B*rr(a,b)+iv.mpf([-e,e])
pos,neg=box(0,L),box(H,1)
assert pos.a>0 and neg.b<0
def m(a,b):
 k0,k2,k4=[(b**(2*i+1)-a**(2*i+1))/(2*i+1)for i in range(3)]
 return list(map(Q,[k0,k2,(k0-k2)/2,k4,(k2-k4)/2,F(3,8)*(k0-2*k2+k4)]))
def integrate(a,b,c):return sum(u*v for u,v in zip(m(a,b),c))
gap=integrate(L,H,D)/(1-Q(l))/lo0
assert gap.b<iv.mpf('3.4e-9')
v=[]
for n,a,b in [('positive',F(0),L),('negative',H,F(1))]:
 e=integrate(a,b,N);d=integrate(a,b,D)
 dl=(d*(1-Q(l))).a;du=(d/(1-Q(l))).b
 s=e.a if n=='positive' else e.b
 assert (s>0 if n=='positive' else s<0)
 c=(4900*s/hi0)
 v.append(dict(sign=n,bounds=[str(a),str(b)],N=e._mpi_,original_D_fraction_lower=(dl/hi0).a._mpi_,ordered_signed_contribution_over_shared_D=(c.a if n=='positive' else c.b)._mpi_))
 print(n,'|n1| range',a,b,'physical signed N',e,'D share lower',(dl/hi0).a,'same total ratio bound',c)
print('uncertain unpaired transition band conditional D upper',gap.b,'strict matched point bounds',pos,neg)
Path('e07_kl_wide_x_macro_q8_polar_cut.json').write_text(json.dumps(dict(scope='full sphere of one fixed x radius; signs on orthant-averaged restored original numerator, not individual unpaired points',bands=v,transition_D_fraction_upper=gap.b._mpi_,parent_join_sha=sha256(p.read_bytes()).hexdigest()),indent=2)+'\n')
