from math import factorial as fact_exp

from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json,sys
sys.path.insert(0,str(Path.cwd()))
P=Path('ifleft74-p2bivar')
p=Path('ifleft74-p2bivar/prepare.py').read_text()
exec(p[:p.index('Qscale=')])
s=Path('ifleft74-loop/geometry.py').read_text()
exec(s[:s.index('base=score')])
P=Path('ifleft74-p2bivar')
G=json.loads(Path('ifleft74-loop/geometry.json').read_text());V=T2|set(map(tuple,G['added']))
p3,p4=(13,15,4,3),(13,15,8,3)
for q in (p3,p4):
 f=[f for f in Y if q in C[f]]
 assert len(f)==4 and all(C[g]&V=={q} for g in f)
 assert all(mm([co(g,t) for t in nb(g) if t!=q])==[7,0,0] for g in f)
 assert mm([co(q,t) for t in nb(q) if tuple(sorted((q,t))) in pure])==[3,0,0]
raw=Path('ifleft74-p2bivar/prepare.py').read_text()
exec(raw[:raw.index('Qscale=')])
def exp_upp(x,N):
 return sum(x**k/fact_exp(k) for k in range(N+1))+x**(N+1)/fact_exp(N+1)/(1-x/(N+2))
# Living p2 and two source-free but actual radial profiles, all factors retained.
assert exp_upp(Q(119,65),80)<Q(25,4)
assert exp_upp(Q(46,3),128)<5*10**6
half={}
for s in (0,1):
 q=(P/f'gate{s}.log').read_text().split()
 assert q[0]=='upper_continuum' and q[2]=='Gxz' and q[4]=='x' and q[7]=='z'
 U,off,x0,x1,z0,z1=map(Q,[q[1],q[3],q[5],q[6],q[8],q[9]])
 assert U+Q('.00115')<Q('-2.1832') and x0-z1-2*Q('.00115')>Q('.088')
 half[str(s)]=dict(finite_upper=ul(U),physical_upper=ul(U+Q('.00115')),transverse_minus_aligned_gap_outward=[ul(z1-x0+Q('.00230')).removeprefix('-'),ul(x1-z0+Q('.00230'))],xz_abs_bound=ul(off))
A=[rd(P/f'raw0-{n}.csv',0) for n in (125,131)]
A={k:[common(x,y) for x,y in zip(A[0][k],A[1][k])] for k in A[0]}
center=rd(Path('ifleft74-tilt-tensor/raw0-125.csv'),0)
T={}
f=fact_exp
L=('z','x','y','diag')
for sign in (-1,1):
 ep=Q(0 if sign==-1 else 1);tr=Q(1,3) if sign==-1 else Q(2,3);u=Q(-4,5) if sign==-1 else Q(-5,13)
 R0,R1=[rd(P/f'end{sign}-{n}.csv',0) for n in (125,131)]
 assert set(R0)==set(R1)==set(L)
 for k in L:
  recon=full_restore(p_eval(A,ep,Q(1),k),tr,Q(1),u)
  for j in range(6):
   z=common(R0[k][j],R1[k][j]); common(z,recon[j])
 ratio=pad(div(R0['z'][0],center['z'][0]),Q('1e-8'))
 assert ratio[0]>Q(4,25)
 T[str(sign)]={'u2':str(u),'all_raw_forward_reversal_agreement':True,'physical_Z_over_old_center_ratio':[ul(-ratio[0]).removeprefix('-'),ul(ratio[1])]}
out=dict(scope='native 8 odd left cycle; 66 left held; actual p2 interacting radial and all axes, u3/u4 spectator radial profiles exactly retained; u1 fixed .6',p2_radials=['-4/5','-5/13'],p2_width='27/65',p3_p4_radials=['-1','1'],full_raw_Z_same_spectators_over_center_lower='4/25',full_raw_Z_fixed_quartet_anchor_lower='4/125000000',hemispheres=half,endpoints=T,evidence={str(P/f):sha256((P/f).read_bytes()).hexdigest() for f in ('prepared.json','gate.cpp','gate0.log','gate1.log','end.cpp','end-1-125.csv','end1-125.csv','end-1-131.csv','end1-131.csv')})
(P/'verified.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
