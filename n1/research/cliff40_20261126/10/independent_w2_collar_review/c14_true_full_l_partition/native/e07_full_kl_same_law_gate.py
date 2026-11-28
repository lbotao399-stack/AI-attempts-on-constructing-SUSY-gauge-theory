from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json
A=Path('e07_true_shell_signed_cancellation.py').read_text()
exec(A[:A.index('def sq(')])
scope='whole physical e,p,r,k,l; moving marked w Haar cap; other original links fixed on each of six frozen sheets'
h48=(F('.002380396344231898'),F('.002380396344231900'))
def hull(it):
 x=list(it);return min(x),max(x)
def box(x,e):f=F(str(x));return f-e,f+e
def normup(x):
 p=10**30;x*=p*p;j=-(-x.numerator//x.denominator);s=isqrt(j)
 return F(s+(s*s<j),p)
def bsum(rows):return tuple(sum(x[i] for x in rows) for i in (0,1))
# These envelopes are deliberately separate from the floating centres.
# A certified full-roster verdict requires an independent roundoff receipt
# tied to this exact joint Q, P, Qe output (not the old one-quiet receipt).
receipt_path=Path('e07_full_kl_joint_directed_error.json')
if not all(Path(f'e07_quiet_kl_joint_moment_{i}.json').exists() for i in range(6)):
 print('BLOCKED: missing joint original sheets',[i for i in range(6) if not Path(f'e07_quiet_kl_joint_moment_{i}.json').exists()])
 raise SystemExit(2)
if not receipt_path.exists():
 print('BLOCKED: need directed original Q/P/Qe centre error receipt for all six')
 raise SystemExit(2)
E=json.loads(receipt_path.read_text())
assert E['scope']==scope
SIG=[]; DEN=[]; DETAILS=[]
from hashlib import sha256
for i in range(6):
 cp=Path(f'e07_quiet_kl_joint_moment_{i}.json'); row=json.loads(cp.read_text())
 c=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 n=json.loads(Path(f'e07_quiet_kl_native_ports_{i}.json').read_text())
 er=E['sheets'][i]
 assert er['sheet']==i and er['data_sha256']==sha256(cp.read_bytes()).hexdigest()
 assert row['count']==356400 and abs(F(c['raw_common'])/F(row['common_no_kl'])-1)<F('1e-35')
 Nq=box(row['kl'][0],F(er['Q_abs']));Pq=box(row['kl'][1],F(er['P_abs']))
 radi=tuple(box(x,F(er['Qe_abs']))for x in row['joint_Qe'])
 Qnorm=normup(sum(max(map(abs,q))**2 for q in radi))
 assert Pq[0]>0
 z={k:F(str(v))for k,v in n['projection_caps'].items()}
 B={k:F(str(v))for k,v in n['right_B'].items()}
 # Joint quiet block after whole old A, Schur task. For Euclidean block
 # bound ||G||₂ <= ||matrix of block-norm caps||₂ <= Frobenius of that scalar matrix.
 C={a+b:z[a+b]+z[a+'A']*2/K*z['A'+b]for a,b in product('kl',repeat=2)}
 cn=normup(sum(x*x for x in C.values()))
 T=2/(1-2*cn);assert T>0 and cn<F('.03')
 za=normup(z['Ak']**2+z['Al']**2);zx=normup(z['kA']**2+z['lA']**2)
 BB=normup(sum((B[a]+z[a+'A']*2/K*B['A'])**2 for a in 'kl'))
 ca=F('.071')/K+za*T*zx/K**2
 BA=B['A']/K+za*T*BB/K
 wt=2*rW;lp=4*ca*wt/(1-ca*wt);lw=48*rW
 pf=(1+2*cn)**8 # rank ≤16 even if coupling is nonzero
 W_err,Qabs=F(0),F(0)
 for cc,ks,ls in zip(c['rows'],n['left_nodal']['k'],n['left_nodal']['l'],strict=True):
  w,_,P,L,g=map(lambda x:F(str(x)),cc);P=(P+F('5e-8'))*pf;L+=F('2e-9');g+=F('2e-12')
  XY=normup((F(str(ks))+F('2e-9'))**2+(F(str(ls))+F('2e-9'))**2)+L*2*za/K
  La=L/K+XY*T*zx/K
  g0=g+L*2/K*B['A']+XY*T*BB
  dg=La*BA*wt/(1-ca*wt)
  W_err+=w*P*(dg+g0*lp)/(1-lp)
  Qabs+=w*P*g0
 dw=rW*(8*max(map(abs,Nq))+40*Qnorm)+Qabs*lw*lw/(2*(1-lw))
 Wp=W_err/(1-lw)+dw
 # Same physical common factor before H, shared across numerator and D.
 C0=F(c['raw_common']);ww=(C0*(1-F('2e-7')),C0/(1-F('2e-7')))
 SIG.append(hull(x*y for x,y in product((Nq[0]-Wp,Nq[1]+Wp),ww)))
 DEN.append((Pq[0]*ww[0]*(1-lp-lw),Pq[1]*ww[1]/(1-lp-lw)))
 DETAILS.append(dict(sheet=i,Q=list(map(str,Nq)),D=list(map(str,Pq)),Wpad=str(Wp),coupled_connector=str(cn)))
s=bsum(SIG);d=bsum(DEN)
# H/w8 interval applies pointwise in w but H is shared across the six
# sheets and k/l, so use the common fixed-w signed enclosure before multiply.
N=hull(x*y*k*l*w for x,y,k,l,w in product(s,h,h48,h48,(wlo,whi)))
D0=hull(x*k*l*w for x,k,l,w in product(d,h48,h48,(wlo,whi)))
assert D0[0]>0
R=hull(x/y for x,y in product(N,D0))
print(scope,'raw numerator',list(map(float,N)),'same uncut denominator',list(map(float,D0)),'ratio',list(map(float,R)))
Path('e07_full_kl_same_law_gate.json').write_text(json.dumps(dict(scope=scope,strict_negative=N[1]<0,physical_before_H=list(map(str,s)),raw_numerator=list(map(str,N)),raw_denominator=list(map(str,D0)),ratio=list(map(str,R)),sheets=DETAILS),indent=2))
