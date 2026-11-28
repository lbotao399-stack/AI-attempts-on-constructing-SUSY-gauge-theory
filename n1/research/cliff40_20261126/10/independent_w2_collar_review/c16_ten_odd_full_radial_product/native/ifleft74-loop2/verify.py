from fractions import Fraction as Q
from math import prod
from pathlib import Path
from hashlib import sha256
import csv,json,sys,contextlib,io
sys.path.insert(0,str(Path.cwd()))
s=Path('ifleft74-loop2/scout.py').read_text()
with contextlib.redirect_stdout(io.StringIO()):exec(s)
from fractions import Fraction as Q
from math import prod
assert len(out)==1 and d==(7,4,5,5)
assert score(B+(d,))[0]==2 and not score(B+(d,))[2]
assert sum(bool(qq&VV) for qq in C.values())==48
assert sum(bool(set(e)&VV) for e in pure)==40
m=[(f,q,co(f,q)[1]) for f in Y if C[f]&VV for q in nb(f) if co(f,q)[1]]
assert sorted(m)==sorted((tuple(f),tuple(q),z) for f,q,z in G['retained_left_marks'])
for q,h,k in [((7,3,4,5),3,2),((7,2,5,5),3,3),((7,3,6,5),2,3),(d,3,3)]:
 assert [mm([co(f,T) for T in nb(f) if T!=q]) for f in sorted(Y) if C[f]&VV=={q}]==[[7,0,0]]*h
 assert mm([co(q,r) for r in nb(q) if tuple(sorted((q,r))) in pure])==[k,0,0]
assert max(3*48+3*24+48, 2*48+3*24+48)==264<2*145
K=Path('ifleft74-loop2')
src=Path('ifleft74-tilt-tensor/verify.py').read_text()
exec(src[src.index('source='):src.index('R={}')])
src=Path('ifleft74-loop/verify.py').read_text()
exec(src[src.index('def closure'):src.index('norm=1-')])
# For r_l upper H_l^2/H_0^2; exponent power=2 yields squares for one path.
def r(l):return Q(1,prod(range(1,2*l+2,2))**4)
# For l>=1 each weighted summand (also multiplied by l) ratio <=1/2.
def qtail(L,p=1,w=0):
 v=lambda l:(2*l+1)*r(l)**p*l**w
 return sum(v(l) for l in range(L,L+4))+2*v(L+4)
a=qtail(1);ad=qtail(1,w=1)
b,c=qtail(2),qtail(3);bd,cd=qtail(2,w=1),qtail(3,w=1)
c2,c2d=qtail(2,2),qtail(2,2,1)
# final l>=2, zero/nonzero terms collapse to i=l or j=l.
# final l=0,1, omitted i>=3 forces j>=2 by Gaunt triangle.
vout=2*c2+b*a*a
dout=4*c2d+bd*a*a+2*b*a*ad # partial: 2 c2 itself has l+i+j=2l
vinner=(1+3*r(1))*2*c*b
dinner=(1+3*r(1))*2*(cd*b+c*bd)+3*r(1)*2*c*b
norm=1-(2*qtail(1,2)+a**3)
v=(vout+vinner)/norm
k=(170*(vout+vinner)+4*(dout+dinner))/norm
err=closure(v,k,424)
assert err<Q('.045'),float(err)
A,B=[rd(K/f'join{n}.csv',0) for n in (145,151)]
J={a:[common(x,y) for x,y in zip(A[a],B[a])] for a in A}
res={a:pr([pad(x,Q('1e-8')*J[a][0][0]) for x in row])['log_kss'] for a,row in J.items()}
low,hi=bounds(res);assert hi+err<0
def outward(x):return ul(x)
print(json.dumps(dict(scope='true native restricted left nine odd cut with two cycles, 65 left odds held; all source axes at p1/p2 radial +.6/-.6 and perpendicular; spectator radials held',new_odd=d,retained_marks=5,thermal_count=424,max_radial_integrand_degree=264,radial_order_rerun='145/151 all 24 overlap',generic_tail_value=outward(v),generic_tail_k=outward(k),mixed_tail=outward(err),finite_upper=outward(hi),physical_upper=outward(hi+err),sha={str(p):sha256(p.read_bytes()).hexdigest() for p in [K/'scout.py',K/'radial.cpp',*[K/f'{g}{n}.csv' for g in ['raw','join'] for n in [145,151]]]}),indent=2))
