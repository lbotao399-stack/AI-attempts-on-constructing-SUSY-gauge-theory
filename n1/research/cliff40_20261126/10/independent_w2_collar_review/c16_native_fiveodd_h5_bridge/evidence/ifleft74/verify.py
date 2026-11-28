from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from math import factorial as fac
import csv,json
root=Path('ifleft74')
text=Path('native48_orbit_shell_sixth_interface89_exact.py').read_text()
exec(text[text.index('def add'):text.index('def raw')])
# Degree24 F, degree48 exp. Uniform tails on the actual visible [4,64] inputs of F.
def final_F(j,g):
 return Q(g**j,4**j*fac(j)*fac(j+1))
t=final_F(25,64)/(1-Q(16,26*27))
e=Q(5**49,fac(49))/(1-Q(5,50))
assert t<Q('1e-20') and e<Q('1e-28')
# F_g,F_gg and all first k variants: crude factors <=(26^2/4^2)*52 in first omitted term;
# their tail progression stays below 1/10. Native source multipliers and <=32
# factors suffice even after 300 thermal-score and 500 curvature envelope scaling.
assert t*max(Q(26**2*52,4**2),52)*500*300*32<Q('1e-10')
def rd(n,prefix='raw'):
 out={}
 for k,*v in csv.reader(open(root/f'{prefix}{n}.csv')):
  R=list(map(Q,v));p=(R[0]+R[1])/2
  z=0 if abs(p)<Q('.01') else (-1 if p<0 else 1)
  key=k,z
  assert key not in out
  a=Q('1e-10')*R[2] # broad tail/serialization absolute raw jet pad in this normalization.
  out[key]=[pad(tuple(R[i:i+2]),a) for i in range(2,14,2)]
 return out
def pr(j):
 z,k,s,t,c,d=j
 A=div(s,z);B=div(k,z);D=sub(div(t,z),mul(A,B));C=sub(div(c,z),mul(A,A))
 E=sub(sub(div(d,z),mul(B,div(c,z))),mul((Q(2),)*2,mul(A,D)))
 return dict(log_s=A,log_k=B,log_ks=D,log_ss=C,log_kss=E)
def conv(j):return {q:[float(x),float(y)] for q,(x,y) in j.items()}
A,B=rd(125),rd(131);assert set(A)==set(B)
res={}
for h,j in A.items():
 assert all(max(x[0],y[0])<=min(x[1],y[1]) for x,y in zip(j,B[h]))
 res[h]=pr(j)
assert len(res)==7
for tag in ('literal_marked_leg','source_complete_patch'):
 na,cb,po=[res[(tag,s)] for s in (-1,0,1)]
 for k,v in na.items():
  e=po[k]
  if k in ('log_s','log_ks'):e=(-e[1],-e[0])
  assert max(v[0],e[0])<=min(v[1],e[1])
assert res['source_complete_patch',1]['log_s'][0]>0 
extras={}
for h in ('free','pole'):
 a,b=rd(125,h),rd(131,h)
 assert set(a)==set(b) and len(a)==3
 for key,ja in a.items():
  assert all(max(x[0],y[0])<=min(x[1],y[1]) for x,y in zip(ja,b[key]))
 extras[h]={str(key):conv(pr(ja)) for key,ja in a.items()}
assert extras['free'][str(('source_complete_patch',1))]['log_s'][0]>0
output={'free_and_pole_cross_checks':extras,'raw_boxes_overlap_125_131':True,'scope':'restricted left original five source marks, p1 oriented, all four separator profiles free, three odds integrated, 71 others fixed anchored, not full left','observables':{str(h):conv(j) for h,j in res.items()},'files':{str(root/q):sha256((root/q).read_bytes()).hexdigest() for q in ['source.cpp','geometry.json','t41.txt','raw125.csv','raw131.csv','free125.csv','free131.csv','pole125.csv','pole131.csv']}}
print(json.dumps(output,indent=2))
(root/'verified.json').write_text(json.dumps(output,indent=2)+'\n')
