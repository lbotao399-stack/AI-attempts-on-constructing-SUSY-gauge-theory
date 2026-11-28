from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from math import prod
import json,csv,sys,subprocess
src0=Path('ifnative-g7-joint/check.py');S=src0.read_text()
exec(S[:S.index("D=Path('ifnative-g7-joint')")])
D=Path('ifnative-g7-sharp')
dims=[(eT,ekT)]*2+[(ef,ekf)]*3
def cost(J):
 vals=[dims[i]for i in J]
 e=prod(x for x,k in vals)
 return e,sum(k*prod(vals[j][0]for j in range(len(vals))if j!=i)for i,(x,k)in enumerate(vals))
# Remaining only T×T, b-fringe pair ℓ>=2 and subsets of size 3+. All
# other quadratic terms and the exact first derivatives cancel by
# normalized independent center angle law at fixed center radials.
bpairtail=sum((2*l+1)*al(l)**4 for l in range(2,8))+2*17*al(8)**4
ct=[cost(J)for j in range(3,6) for J in combinations(range(5),j)]
rem=eT**2+bpairtail+sum(e for e,k in ct)
heat=2*eT*ekT+304*bpairtail+sum(k for e,k in ct)
cap=(1+ec)**3-1; capk=3*(1+ec)**2*ekc
bulk_hi=prod(1+e for e,k in dims);bulk_k=sum(k*bulk_hi/(1+e)for e,k in dims)
rem+=cap*bulk_hi
heat+=capk*bulk_hi+cap*bulk_k
assert rem<Q('.003') and heat<Q('1')
inputs=[
 (Q(9,41),0,0,Q(40,41)), (Q(3,5),Q(4,5),0,0), (-Q(3,5),0,Q(4,5),0),
 (Q(5,13),0,0,Q(12,13)),(-Q(9,41),0,Q(40,41),0),(Q(3,5),0,Q(12,25),Q(16,25))]
def extra(args):
 x,y=args[2][1:],args[5][1:]
 return (sum(a*b for a,b in zip(x,y)),sum(a*a for a in x),sum(b*b for b in y))
def read(s):return list(zip(*[iter(map(Q,s))]*2))
if len(sys.argv)==2:
 J=json.loads(sys.argv[1]);inputs=[tuple(map(Q,J[str(list(p))]))for p in front]
 assert len(J)==6
 args=[x[0]for x in inputs]+list(extra(inputs))
 assert all(abs(v.numerator)<2**63 and 0<v.denominator<2**63 for v in args)
 raws=[read(subprocess.check_output([str(D/'solve'),f'native48_orbit_shell_sixth_4ax_input_{n}.txt',*map(str,args)],text=True).strip().split(','))for n in (145,151)]
else:
 assert len(sys.argv)==1
 assert extra(inputs)==(Q(48,125),Q(16,25),Q(16,25))
 raws=[read(a)for a in csv.reader((D/'raw.csv').open())]
assert all(len(x)==4 and sum(y*y for y in x)==1 for x in inputs)
assert -Q(4,5)<=inputs[2][0]<=-Q(5,13)
z,k,c,ck=[(max(x[0],y[0]),min(x[1],y[1]))for x,y in zip(*raws)]
assert all(x<=y for x,y in [z,k,c,ck]) and z[0]>0 and k[0]>0
zm=z[1]/(1-ne)
def pad(x,e):return x[0]-e,x[1]+e
def add(x,y):return x[0]+y[0],x[1]+y[1]
z=pad(z,ne*zm);k=pad(k,nk*zm)
c=pad(c,ne*zm);ck=pad(ck,nk*zm)
# Identical upper/lower contexts make their retained quadratic d_T²
# nonnegative pointwise. It only enlarges the upper residual, never lower.
rm=rem-eT**2
assert rm>0
Z0=add(z,c);K0=add(k,ck)
Z=(Z0[0]-rm*z[1],Z0[1]+rem*z[1])
K=(K0[0]-rm*k[1]-heat*z[1],K0[1]+rem*k[1]+heat*z[1])
assert Z[0]>0 and K[0]>0
if len(sys.argv)==1: assert c[0]>0 and ck[0]>0
fmt=lambda x:[str(q)for q in x]
out=dict(scope='Native G7 all 13 odds; exact angular singleton/most pair cancellations and actual ℓ1 p2-v fringe covariance integrated through native heat and geometry; remainder paid',boundary={str(list(x)):list(map(str,v))for x,v in zip(front,inputs)},reference_Z_K=list(map(fmt,[z,k])),actual_b_l1_angle_correction_Z_K=list(map(fmt,[c,ck])),correction_relative_to_Z_K=[list(map(float,[c[0]/z[1],c[1]/z[0]])),list(map(float,[ck[0]/k[1],ck[1]/k[0]]))],genuine_correction_cosine='3/5 in default noncentral fixture only',residual_weight_bounds=[-float(rm),float(rem)],residual_weight_thermal=float(heat),true_Z_K_S_M=list(map(fmt,[Z,K,(Q(0),Q(0)),(Q(0),Q(0))])),physical_output_approx=[list(map(float,x))for x in [Z,K]],B_approx=[float(K[0]/Z[1]),float(K[1]/Z[0])],units='divided through by actual common cap Haar mass cubed',full_A34=False,p1_p2_island_sign=False,sha={str(p.relative_to(Path.cwd())if p.is_absolute()else p):sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),src0,D/'solve.cpp',D/'raw.csv',Path('ifnative-g7-joint/receipt.json')]})
print(json.dumps(out,indent=2))
