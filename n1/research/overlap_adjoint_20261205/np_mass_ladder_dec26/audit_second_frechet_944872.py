"""Independent compact mixed Wick polynomial (unrestricted spin/color 12 indices)."""
import numpy as np,json,zipfile,hashlib
from pathlib import Path
import bridge as B, anomaly_readers as A
path='second_frechet_944872_compact.npz'
with zipfile.ZipFile(path) as f:assert f.testzip() is None
z=np.load(path,allow_pickle=False);assert all(z[k].dtype.kind!='O' for k in z.files);orig={tuple(x):i for i,x in enumerate(z['origins'])};old=json.load(open('second_frechet_944872.jsonl'))
g5=np.diag([1,1,-1,-1]);cm=-A.CI;ax=np.array([np.kron(cm@g@g5,np.eye(3)) for g in B.G]);mp=np.kron(cm@(np.eye(4)+g5)/2,np.eye(3));mm=np.kron(cm@(np.eye(4)-g5)/2,np.eye(3))
def K(a,b,M,N):return -.25*(np.einsum('ij,kl,ik,jl->',a,b,M,N,optimize=True)+np.einsum('ij,kl,ik,jl->',a,b,N,M,optimize=True))
def FC(M,N):return sum(K(a,a,M,N) for a in ax)+2*(K(mp,mm,M,N)+K(mm,mp,M,N))
def m(M):return .5*np.einsum('mij,ij->m',ax,M)
errs=[];tot=[]
for j,((x,y),M,N) in enumerate(zip(z['pairs'],z['prime_cross'],z['second_cross'])):
 xx=orig[tuple(x)];yy=orig[tuple(y)];xx1=m(z['prime_local'][xx]);yy1=m(z['prime_local'][yy]);xx2=m(z['second_local'][xx]);yy2=m(z['second_local'][yy])
 c2=FC(M,M);c3=FC(M,N);l2=xx1@yy1;l3=(xx2@yy1+xx1@yy2)/2
 row=np.array([c2,c3,l2,l3]);r=old['profile_data'][j]
 ref=np.array([r[k]['real']+1j*r[k]['imag'] for k in ('c2','c3','l2','l3')]);errs.append(abs(row-ref));tot.append(row)
print(json.dumps(dict(archive_sha256=hashlib.sha256(Path(path).read_bytes()).hexdigest(),maxerr=np.max(errs,axis=0).tolist(),aggregate=[[x.real,x.imag] for x in np.sum(tot,axis=0)])))
