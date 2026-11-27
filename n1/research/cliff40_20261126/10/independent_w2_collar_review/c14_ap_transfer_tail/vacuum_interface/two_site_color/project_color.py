import pathlib,hashlib,io,json,os,numpy as np
from contextlib import redirect_stdout
from scipy.linalg import block_diag
parent=pathlib.Path(__file__).resolve().parent
path=parent.parent/'two_site_partial_trace'/'check.py'
if not path.is_file(): path=pathlib.Path(os.environ['TWO_SITE_CHECK'])
raw=path.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='ce9831c60ed4e0ce27ac34ac85e9e7742fbc404156727a26cefe832931ea0c8d'
base={'__file__':str(path)}
with redirect_stdout(io.StringIO()):
    exec(compile(raw,str(path),'exec'),base)
min_pivot=float('inf')
G=base['G'];k=base['k']
def pf(A):
    A=(A-A.T)/2
    global min_pivot
    p=1.+0j
    for i in range(0,len(A),2):
        j=i+1+np.argmax(abs(A[i,i+1:]))
        if j!=i+1:
            A[[i+1,j],:]=A[[j,i+1],:]
            A[:,[i+1,j]]=A[:,[j,i+1]]
            p=-p
        a=A[i,i+1]
        min_pivot=min(min_pivot,float(abs(a)))
        assert abs(a)>1e-10, "small Pf pivot; do not replace with zero"
        p*=a
        u=A[i,i+2:].copy();v=A[i+1,i+2:].copy()
        A[i+2:,i+2:]+=(np.outer(v,u)-np.outer(u,v))/a
    return p
grp=[np.diag(s)@np.roll(np.eye(3),j,axis=1) for s in
     [(1,1,1),(-1,-1,1),(-1,1,-1),(1,-1,-1)] for j in (0,1,2)]
rho=[round(np.trace(R)) for R in grp]
assert sum(rho)==0
assert sum((t*t+round(np.sum(R*R.T)))//2-1 for R,t in zip(grp,rho))==0
def term(x,y):
    R=block_diag(x,y,x,y); Z=np.zeros((12,12))
    Dinv=-np.block([[Z,-R.T],[R,Z]])/(2*k)
    return pf(Dinv+G)/pf(Dinv)
a=term(np.eye(3),np.eye(3))
vals=np.array([term(x,y) for x in grp for y in grp])
ratio=vals.mean()
assert abs(a-np.exp(base['exact_log']))<1e-10 and abs(ratio.imag)<1e-10
assert 1 <= ratio.real <= a.real
print(json.dumps(dict(site_pair=[int(base['x']),int(base['y'])],points=len(vals),projected=float(ratio.real),imag_residual=float(abs(ratio.imag)),unprojected=float(a.real),min_pivot=min_pivot),indent=2))
