import ast,hashlib,json,math,sys
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
p=Path(__file__).resolve().parent
import subprocess
subprocess.run([sys.executable,"-B","-W","error",str(p/"finite.py"),sys.argv[1],
                "--anchors",str(p/"finite_solutions.npy"),"--strict-ball-anchor"],
               check=True,stdout=subprocess.DEVNULL)
def mul(a,b):
 w,x,y,z=a;W,X,Y,Z=b
 return w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W
def inv(a):return a[0],-a[1],-a[2],-a[3]
field=json.loads((p/'field.json').read_text())['indexed_perturbed']
assert hashlib.sha256(json.dumps(field,sort_keys=True).encode()).hexdigest()=='946b171d654a05f598131b6e49b747524c6ab197ab7538b97bb3473b06191cda'
d={ast.literal_eval(k):tuple(map(F,v)) for k,v in field.items()}
assert all(sum(q*q for q in x)==1 for x in d.values())
P=list(product(range(2),repeat=4));ix={k:i for i,k in enumerate(P)}
def sh(x,j):
 y=list(P[x]);y[j]^=1
 return ix[tuple(y)]
acts=81*sum(1-mul(mul(d[x,i],d[sh(x,i),j]),mul(inv(d[sh(x,j),i]),inv(d[x,j])))[0]
 for x in range(16) for i,j in combinations(range(4),2))
assert acts>0
R=F(1,10**9); delta=8*R; V=1296; npl=6*V
g=F(109,1000); gnew=g-delta
assert gnew>F(1,10)
# Schur difference bound via left/right exact elimination graphs.
c=delta*(1+F(1,64)/g)*(1+(F(1,64)+delta)/gnew)
s=F(1,64)**2*F(3,10**7)*800
assert s-c>F(4,10**8)
Smax=acts+4*npl*R
beta=8;h=F(49,330)*R**3
log10=4*V*math.log10(float(h))-7774+2*math.log10(4e-8)-beta*float(Smax)/math.log(10)
print(json.dumps(dict(mass='-163/10240000',radius=str(R),reference_action_rounded=float(acts),bound_action_rounded=float(Smax),
    gap_original_schur=str(s),schur_perturb_bound=str(c),
    ball_complement_gap_floor='1/10',ball_schur_gap_floor='1/25000000',
    Haar_perlink_floor=str(h),negative_unnormalized_abs_weight_log10_lower_diagnostic=log10),indent=2))
