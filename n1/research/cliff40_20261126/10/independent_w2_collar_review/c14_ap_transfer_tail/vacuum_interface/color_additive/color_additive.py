import pathlib,os,hashlib,io,json
from contextlib import redirect_stdout
import numpy as np
from scipy.linalg import block_diag
from math import comb
from fractions import Fraction as F
p=pathlib.Path(__file__).resolve().parent
def pinned(sibling,name,key,sha):
    f=p.parent/sibling/name
    if not f.is_file(): f=pathlib.Path(os.environ[key])
    raw=f.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==sha
    return f,raw
up,raw=pinned('cluster_connection','cluster.py','CLUSTER_CHECK','c18019adc55ad3f351c19192beab20a10b8e9ec4098ef41b1467fecd87bf1ade')
v={'__file__':str(up)}
with redirect_stdout(io.StringIO()):
    exec(compile(raw,str(up),'exec'),v)
# Reuse only the pinned finite Pf routine and quadrature, not its point solve.
pf_src,raw=pinned('two_site_color','project_color.py','COLOR_CHECK','dc50e4040de55887402709e19791f83b0738c9087f5067792a500158295cddd9')
s=raw.decode()
min_pivot=float('inf')
exec(s[s.index('def pf('):s.index('def term(')])
a,z=F(3,2),F(1,8)
assert abs((a*a-z*z)-a*a)==z*z # Pf 4x4, sharp single even cross term
G,xx,yy,xy,t=v['G'],v['xx'],v['yy'],v['xy'],2*v['k']
def Jinv(R):
    Z=np.zeros_like(R);return -np.block([[Z,-R.T],[R,Z]])
def prep(rot,G):
    U=Jinv(block_diag(rot,rot))
    A=U+t*G
    return A,pf(U),np.linalg.norm(A,2)
xs=[prep(R,xx) for R in grp];ys=[prep(R,yy) for R in grp]
C=t*xy;delta=np.linalg.norm(C,2)
def bd(a,b,d):return sum(comb(12,2*k)*d**(2*k)*(a*b)**(6-k) for k in range(1,7))
rows=[]
for X,dx,ax in xs:
    for Y,dy,ay in ys:
        joint=pf(np.block([[X,C],[-C.T,Y]]))/(dx*dy)
        sep=pf(X)*pf(Y)/(dx*dy)
        cap=bd(ax,ay,delta)
        assert abs(joint-sep)<cap
        rows.append((joint,sep,cap))
R=np.asarray(rows)
print(json.dumps(dict(pairs=len(R),diag_max_x=float(max(t[-1] for t in xs)),diag_max_y=float(max(t[-1] for t in ys)),cross_norm=float(delta),projected=float(R[:,0].mean().real),separate=float(R[:,1].mean().real),connected=float(np.mean(R[:,0]-R[:,1]).real),max_row_delta=float(max(abs(R[:,0]-R[:,1]))),uniform_bound=float(bd(max(t[-1] for t in xs),max(t[-1] for t in ys),delta)),min_pivot=min_pivot),indent=2))
