from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
import csv,json,contextlib,sys,io
sys.path.insert(0,str(Path.cwd()))
D=Path('ifleft74-cycle5')
with contextlib.redirect_stdout(io.StringIO()):exec((D/'rank.py').read_text())
from fractions import Fraction as Q
from math import prod
s=Path('ifleft74-tilt-tensor/verify.py').read_text();exec(s[s.index('source='):s.index('R={}')])
s=Path('ifleft74-loop/verify.py').read_text();exec(s[s.index('def closure'):s.index('norm=1-')])
s=Path('ifleft74-loop2/verify.py').read_text();exec(s[s.index('def r(l):'):s.index('k=(170')])
k=(530*(vout+vinner)+4*(dout+dinner))/norm
err=closure(v,k,694)
def mix(e,ek):
 L=e/(1-e);g=ek/(1-e);E=Q(390);A=Q(1);Ak=Q(5);U=Q(5);Uk=Q(257,8)
 return Uk*L+U*E*(2*L+L*L)+U*g+2*A*L*(Ak+A*E)+2*A*(Ak*L+A*E*(2*L+L*L)+A*g)
gb=json.loads(Path('ifleft74-cycle4/g-average-verified.json').read_text())
ib=json.loads(Path('ifleft74-cycle4/budget.json').read_text())
ang=mix(Q(gb['conditional_angular_effective_eps']),Q(gb['conditional_angular_effective_eps_k_after_density_score']))
rad=mix(Q(ib['U_shape_drift']),Q(ib['U_shape_k_drift']))
def a(l):return Q('.043356') if l==1 else Q('.0009452')if l==2 else Q(1,prod(range(1,2*l+2,2))**2)
def wt(l):return (2*l+1)*a(l)**6
def tail(f):return sum(f(i)for i in range(1,7))+2*f(7)
eps=tail(wt);epk=tail(lambda l:wt(l)*(348+12*l))
nang=mix(eps,epk)
def load(n):
 g={}
 for tag,l,a,c,*s in csv.reader((D/f'all{n}.csv').open()):
  if tag!='corridor':continue
  x=list(map(Q,s));g[int(l),int(a),int(c)]=tuple(x[:2]),tuple(x[2:])
 assert len(g)==8
 return g
A,B=map(load,(145,151));K={k:[common(x,y)for x,y in zip(A[k],B[k])]for k in A}
# Exact non-scalar orientation witness. Pay F finite Taylor error by ultra-small relative enclosure.
q=mul(div(K[1,1,1][0],K[0,1,1][0]),(Q('.99999999'),Q('1.00000001')))
assert q[0]>0
from math import factorial as fac
def f7(g):return sum((Q(g)**n/Q(4**n*fac(n)*fac(n+1))for n in range(25)),Q(0))
fact=(f7(Q('41.6'))/f7(Q('58.4')))**2
radial=pad(mul(div(K[0,1,1][0],K[0,-1,-1][0]),(fact,fact)),Q('1e-8'))
assert radial[1]<Q('.99')
A,B=[rd(D/f'join{n}.csv',0) for n in (145,151)]
J={a:[common(x,y)for x,y in zip(A[a],B[a])]for a in A}
res={a:pr([pad(x,Q('1e-8')*J[a][0][0])for x in row])['log_kss'] for a,row in J.items()}
lo,hi=bounds(res);ub=hi+err+ang+nang;assert ub<0
amb=err+ang+rad+nang
print(json.dumps(dict(scope='18 native left odd cut with actual fifth cycle, 56 held; canonical perpendicular all source axes',cycle_rank=5,E=694,centered_E=390,existing_unaries_removed_monopole_ratio_plus_over_minus=[ul(-radial[0]).removeprefix('-'),ul(radial[1])],physical_ell1_over_ell0_at_a_c_plus=[ul(-q[0]).removeprefix('-') if q[0]>Q('1e-12') else str(q[0]),ul(q[1])],canonical_finite_upper=ul(hi),canonical_true_upper=ul(ub),exact_raw_overlap_24=True,independent_corridor_value_k_overlap_16=True,physical_transfer_costs_outward=[ul(err),ul(ang),ul(rad),ul(nang)],wide_transfer_total_upper=ul(amb),new_corridor_eps=ul(eps),new_corridor_eps_k=ul(epk),sha256={str(p):sha256(p.read_bytes()).hexdigest()for p in [D/'radial.cpp',D/'rank.py',D/'geometry.json',*[D/f'{s}{n}.csv'for n in (145,151)for s in ('all','join')],Path('ifleft74-cycle4/g-average-verified.json'),Path('ifleft74-cycle4/budget.json')]}),indent=2))
