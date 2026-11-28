from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from math import prod
import csv,sys,io,contextlib,json
sys.path.insert(0,str(Path.cwd()))
D=Path('ifleft74-loop3')
s=(D/'scout.py').read_text()
with contextlib.redirect_stdout(io.StringIO()):exec(s)
from fractions import Fraction as Q
from math import prod
T=(7,2,7,5);b=(7,2,5,5);c=(7,3,6,5);v=(7,2,6,5)
W=V0|{T}
assert C[v]&W=={b,c,T}
assert all(co(v,x)==(1,0) for x in nb(v))
assert mm([co(v,x) for x in nb(v) if x not in W])==[5,0,0]
assert len(L-(W-P))==64
assert mm([co(T,x) for x in nb(T) if tuple(sorted((T,x))) in pure])==[3,0,0]
U0=[x for x in Y if C[x]&W=={T}]
assert len(U0)==4 and all(mm([co(x,y) for y in nb(x) if y!=T])==[7,0,0] for x in U0)
assert sum(bool(q&W) for q in C.values())==52 and sum(bool(set(e)&W) for e in pure)==43
assert len([(f,q) for f in Y if C[f]&W for q in nb(f) if co(f,q)[1]])==5
src=Path('ifleft74-tilt-tensor/verify.py').read_text()
exec(src[src.index('source='):src.index('R={}')])
src=Path('ifleft74-loop/verify.py').read_text()
exec(src[src.index('def closure'):src.index('norm=1-')])
src=Path('ifleft74-loop2/verify.py').read_text()
exec(src[src.index('def r(l):'):src.index('k=(170')])
k=(205*(vout+vinner)+4*(dout+dinner))/norm
err=closure(v,k,459);assert err<Q('.051')
def get(n):
 r={}
 for typ,l,i,j,*s in csv.reader((D/f'all{n}.csv').open()):
  if typ not in ('hyper','old'):continue
  p=list(map(Q,s));r[(typ,int(l),int(i),int(j))]=tuple(p[:2]),tuple(p[2:])
 assert len(r)==24
 return r
A,B=map(get,(145,151));assert set(A)==set(B)
W={k:[common(x,y) for x,y in zip(A[k],B[k])] for k in A}
# Show H' cannot be only a single case-independent scalar multiple of H.
# Keep exact zeroth-mode transfer; conditional image is tested at distinct true endpoints.
new,old=[W[(p,0,1,1)][0] for p in ('hyper','old')]
new2,old2=[W[(p,0,-1,-1)][0] for p in ('hyper','old')]
w=pad(div(div(new,old),div(new2,old2)),Q('1e-8'))
assert w[1]<1 or w[0]>1
# Genuine orientation structure and independent active-source output.
a=[pad(div(W[(p,1,1,1)][0],W[(p,0,1,1)][0]),Q('1e-8'))for p in ('hyper','old')]
assert a[0][1]<a[1][0] or a[1][1]<a[0][0]
A,B=[rd(D/f'join{n}.csv',0) for n in (145,151)]
J={a:[common(x,y) for x,y in zip(A[a],B[a])] for a in A}
res={a:pr([pad(x,Q('1e-8')*J[a][0][0]) for x in row])['log_kss'] for a,row in J.items()}
low,hi=bounds(res);assert hi+err<0
out=lambda x:[ul(-x[0]).removeprefix('-'),ul(x[1])]
print(json.dumps(dict(scope='ten left odds with formerly frozen real rank-three link released; 64 other left odds held, original five marks',site=T,c1=(7,2,6,5),raw_score_cap=459,kernel_zeroth_ratio_of_ratios=out(w),actual_l1_over_l0={p:out(w) for p,w in zip(('new','old'),a)},exact_ray_degree_max=268,independent_24_Hnew_Hold_anchor_windows=True,independent_all_24_physical_raw_jets_at_canonical_perpendicular=True,full_angular_tail=ul(err),finite_anchor_upper=ul(hi),true_anchor_upper=ul(hi+err),sha256={str(p):sha256(p.read_bytes()).hexdigest()for p in [D/'scout.py',D/'radial.cpp',D/'transfer.inc',*[D/f'{s}{n}.csv' for n in (145,151) for s in ('all','join')]]}),indent=2))
