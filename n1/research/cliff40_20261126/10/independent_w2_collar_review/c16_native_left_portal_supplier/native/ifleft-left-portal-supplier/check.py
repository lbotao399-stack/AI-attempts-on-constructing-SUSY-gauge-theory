from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
import csv,json,subprocess,sys
N0=Path('ifleft-right-island-custody/check.py')
exec(N0.read_text().split('I=[(')[0])
from fractions import Fraction as Q
from math import factorial as fac
D=Path('ifleft-left-portal-supplier')
x=(6,3,4,2); pin=(5,3,4,3);q=(7,3,4,1)
EV={(6,2,4,2):None,(6,3,3,2):None,(5,3,4,2):pin,(6,3,4,1):q}
assert x in H and q in H and set(nb(x))&Y==set(EV)
assert len(set(nb(x))-set(EV))==4
assert all(co(x,y)==(1,0) and y not in L|R|P|Y|Yr for y in set(nb(x))-set(EV))
for y,j in EV.items():
 assert set(nb(y))&(L|R|P)==({x} if j is None else {x,j})
 assert len(nb(y))==8 and all(co(y,v)==(1,0) for v in nb(y))
# Uniform true-vs-finite product tail, no signed cancellation assumption.
ge=Q(16**25,fac(25)*fac(26))/(1-Q(16,26*27))
gk=50*Q(16**25,fac(25)*fac(26))/(1-Q(16,25*27))
ee=Q(4**49,fac(49))/(1-Q(4,50))
ek=49*Q(4**49,fac(49))/(1-Q(4,49))
assert ge<Q('2.1e-22') and gk<Q('1.1e-20')
# F>=1, e^(-4)>=1/55, log thermal derivative magnitudes per F<=8.
e0=4*ge+55*ee
e1=4*gk+55*ek+72*e0
assert e0<Q('1e-20') and e1<Q('1e-18')
def interv(a,b):return max(a[0],b[0]),min(a[1],b[1])
def expand(r):
 z,kk,pk=r
 assert z[0]>0 and kk[0]>0 and pk[0]>0
 ee=z[1]/(1-e0)
 zz=a(z,(-ee*e0,ee*e0));kk=a(kk,(-ee*e1,ee*e1));pk=a(pk,(-ee*e1,ee*e1))
 return zz,kk,pk
def rat(x):return [str(-Q(up(-x[0]))),up(x[1])]
def row(rr):return list(zip(*[iter(map(Q,rr))]*2))
inputs=[('9/41','0','0','40/41','3/5','0','4/5','0'),('105/233','0','0','208/233','9/41','0','40/41','0'),('9/41','0','0','40/41','3/5','0','0','4/5')]
if len(sys.argv)==9:
 inputs=[tuple(sys.argv[1:])]
 S=[]
 for order in (145,151):
  for x in inputs:
   assert all(sum(Q(a)**2 for a in x[i:i+4])==1 for i in (0,4))
   S.append(row(next(csv.reader([subprocess.check_output([str(D/'solve'),f'native48_orbit_shell_sixth_4ax_input_{order}.txt',*x],text=True).strip()]))))
else:
 assert len(sys.argv)==1
 S=[row(rr)for rr in csv.reader((D/'raw.csv').open())]
n=len(inputs);assert len(S)==2*n
V=[]
for j in range(n):
 rr=[interv(a,b)for a,b in zip(S[j],S[n+j])]
 assert all(a<=b for a,b in rr)
 V.append(expand(rr))
out=[]
for x,(z,kk,pk) in zip(inputs,V):
 out.append(dict(arguments=x,jets=list(map(rat,[z,kk,(Q(0),Q(0)),(Q(0),Q(0))])),B=rat(d(kk,z)),portal_only_K=rat(pk),portal_only_B=rat(d(pk,z))))
if n==3:
 dd=d(V[2][0],V[0][0]);assert dd[0]>1
else:dd=None
print(json.dumps(dict(scope='native left unrestricted odd x and four incident even factors, no source contact inside; retains p1 and true left exterior q',values=out,same_radials_aligned_over_orthogonal_weight=rat(dd) if dd else None,native_exterior_integrated=False,sha={str(p.relative_to(Path.cwd())if p.is_absolute() else p):sha256(p.read_bytes()).hexdigest()for p in [Path(__file__),D/'solve.cpp',D/'raw.csv',N0,Path('native48_orbit_shell_sixth_4ax_input_145.txt'),Path('native48_orbit_shell_sixth_4ax_input_151.txt')]}),indent=2))
