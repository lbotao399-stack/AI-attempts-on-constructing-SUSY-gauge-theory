from pathlib import Path
from fractions import Fraction as Q
from math import prod
from hashlib import sha256
import json,csv,contextlib,sys,io
sys.path.insert(0,str(Path.cwd()))
D=Path('ifleft74-cycle3')
with contextlib.redirect_stdout(io.StringIO()):exec((D/'scout.py').read_text())
from fractions import Fraction as Q
from math import prod
assert len(L-(V1-P))==62
assert sum(bool(q&V1) for q in C.values())==59
assert sum(bool(set(e)&V1) for e in pure)==49
assert len([(f,q) for f in Y if C[f]&V1 for q in nb(f) if co(f,q)[1]])==5
src=Path('ifleft74-tilt-tensor/verify.py').read_text()
exec(src[src.index('source='):src.index('R={}')])
src=Path('ifleft74-loop/verify.py').read_text()
exec(src[src.index('def closure'):src.index('norm=1-')])
src=Path('ifleft74-loop2/verify.py').read_text()
exec(src[src.index('def r(l):'):src.index('k=(170')])
k=(289*(vout+vinner)+4*(dout+dinner))/norm
err=closure(v,k,521);assert err<Q('.060')
# Tail from the true p2→f→g→t→V arm relative to its positive zeroth mode.
p=lambda j:Q(1,prod(range(1,2*j+2,2)))
A1,A2=Q('.043356'),Q('.0009452')
def wgt(j):
 a=(A1 if j==1 else A2 if j==2 else p(j)**2)
 return (2*j+1)*a**3*(Q('.314') if j==1 else p(j))
eps=sum(wgt(j) for j in range(1,7))+2*wgt(7)
epk=sum(wgt(j)*(226+7*j) for j in range(1,7))+2*wgt(7)*(226+7*7)
ll=eps/(1-eps);gt=epk/(1-eps)
E,A,Ak,U,Uk=map(Q,[289,1,5,5,Q(257,8)])
allow=Uk*ll+U*E*(2*ll+ll*ll)+U*gt+2*A*ll*(Ak+A*E)+2*A*(Ak*ll+A*E*(2*ll+ll*ll)+A*gt)
assert allow<Q('.5')
def read(n):
 r={}
 for typ,*z in csv.reader((D/f'all{n}.csv').open()):
  if typ not in ('attach','prevt'):continue
  sg,*ss=z;r[(typ,int(sg))]=tuple(map(Q,ss[:2])),tuple(map(Q,ss[2:]))
 assert len(r)==4
 return r
A,B=map(read,(145,151))
a={k:[common(x,y)for x,y in zip(A[k],B[k])] for k in A}
rx=pad(div(div(a['attach',1][0],a['prevt',1][0]),div(a['attach',-1][0],a['prevt',-1][0])),Q('1e-8'))
assert rx[1]<1 or rx[0]>1
A,B=[rd(D/f'join{n}.csv',0) for n in (145,151)]
J={a:[common(x,y) for x,y in zip(A[a],B[a])] for a in A}
res={a:pr([pad(x,Q('1e-8')*J[a][0][0]) for x in row])['log_kss'] for a,row in J.items()}
low,hi=bounds(res);ans=hi+err+allow;assert ans<0
out=lambda x:[ul(-x[0]).removeprefix('-'),ul(x[1])]
print(json.dumps(dict(scope='bottom twelve left odd with true native three-cycle; all source axes canonical p1=.6 p2=-.6 perpendicular, 62 held',added=[(6,3,8,4),(7,3,8,5)],E=521,centered_E=289,new_corridor_alpha=ul(eps),new_corridor_alpha_k=ul(epk),new_corridor_same_law_mixed_omission=ul(allow),retained_chain_angular_tail_mixed=ul(err),finite_upper=ul(hi),true_anchor_upper=ul(ans),radial_old_new_k0_shape_ratio=out(rx),both_145_151_all_24_native_jet_overlap=True,sha256={str(p):sha256(p.read_bytes()).hexdigest()for p in [D/'scout.py',D/'radial.cpp',D/'join.cpp',Path('if90_uniform_modes.py'),*[D/f'{s}{n}.csv' for n in (145,151) for s in ('all','join')]]}),indent=2))
