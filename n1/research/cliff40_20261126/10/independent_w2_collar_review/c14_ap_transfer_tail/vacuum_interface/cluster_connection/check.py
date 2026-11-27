import pathlib,sys,time,json,hashlib,io,os
from contextlib import redirect_stdout
import numpy as np
from scipy.linalg import lu_factor,lu_solve
from fractions import Fraction as F
# exact inherited two-mode check: det B+|a|² updates to det B+2κ d+|a|².
b,d,h,a,k=2,3,1,2,F(1,8)
assert ((b+2*k)*d-h*h+a*a)/F(b*d-h*h+a*a)==F(13,12)
here=pathlib.Path(__file__).resolve().parent
t=time.monotonic()
base=here.parent/'native_point'/'check.py'
if not base.is_file(): base=pathlib.Path(os.environ['NATIVE_POINT_CHECK'])
raw=base.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='562dd072954c7677802b728b40ed4b1ca1bd18e8757150b97ef6f3e4c4ed2d22'
v={}
with redirect_stdout(io.StringIO()):
    exec(compile(raw,str(base),'exec'),v)
B,A,k,nxt=v['B'],v['A'],v['k'],v['nxt']
x,y=0,int(nxt[nxt[nxt[0,0],0],0]); ss=np.r_[3*x:3*x+3,3*y:3*y+3]
n=A.shape[0]; i=np.r_[ss,ss+B.shape[0]]
sel=np.r_[i,i+n]
BF=np.kron(np.eye(2),B)
Q=np.block([[A,-BF.T],[BF,A.conj().T]])
rhs=np.zeros((2*n,24),complex);rhs[sel,np.arange(24)]=1.
G=lu_solve(lu_factor(Q,overwrite_a=True,check_finite=True),rhs)[sel,:]
J=np.block([[np.zeros((12,12)),-np.eye(12)],[np.eye(12),np.zeros((12,12))]])
sgn,lg=np.linalg.slogdet(np.eye(24)+2*k*np.concatenate((G[:,12:],-G[:,:12]),axis=1))
assert abs(sgn-1)<1e-10
exact_log=.5*lg
BB=B.copy();BB[ss,ss]+=2*k
direct=sum(v['logvac'](BB,A))-sum(v['logvac'](B,A))
assert abs(exact_log-direct)<1e-10 and exact_log>=0
bg=12*np.log1p(2*k/(1-6*k))
assert exact_log<=bg
print(json.dumps(dict(site_pair=[x,y],modes=12,update_rank=24,log_ratio=exact_log,
 ratio=np.exp(exact_log),direct_log=direct,abs_delta=abs(exact_log-direct),
 analytic_log_upper=bg,wall_s=time.monotonic()-t),indent=2))
