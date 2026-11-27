import sys,hashlib,json,time,types,io,argparse
from pathlib import Path
import numpy as np
from scipy.linalg import cholesky,solve_triangular
from scipy.linalg.blas import zgemm
from fractions import Fraction
parser=argparse.ArgumentParser()
for option in ('native-wilson','field'): parser.add_argument('--'+option,type=Path,required=True)
args=parser.parse_args()
source=args.native_wilson.read_bytes()
assert hashlib.sha256(source).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
m=types.ModuleType('wilson_gauge')
exec(compile(source,str(args.native_wilson),'exec'),m.__dict__)
geometry,adjoint,mul,inv=(getattr(m,x) for x in ('geometry','adjoint','mul','inv'))
t=time.monotonic()
raw=np.load(io.BytesIO(args.field.read_bytes()),allow_pickle=False)
digest=hashlib.sha256(np.ascontiguousarray(raw,dtype='<f8').tobytes()).hexdigest()
assert digest=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
N=6; sites=N**3; mass=Fraction(-1,5184); k=float(1/(8+2*mass))
coords,fwd,_=geometry(N)
sel=np.flatnonzero(coords[:,0]==0); U=raw[sel,1:]; assert U.shape==(sites,3,4)
ix=np.full(len(coords),-1);ix[sel]=np.arange(sites); nxt=ix[fwd[sel,1:]]; assert np.min(nxt)>=0
P=np.array(([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]))
eps=np.array([[0,1],[-1,0]])
def op(u):
    R=adjoint(u); B=np.eye(3*sites); A=np.zeros((6*sites,6*sites),complex)
    for i in range(3):
        T=np.zeros_like(B)
        for x,y in enumerate(nxt[:,i]): T[3*x:3*x+3,3*y:3*y+3]=R[x,i]
        B-=k*(T+T.T)
        A+=1j*k*np.kron(eps@P[i],T-T.T)
    ret=[]
    for i,j in ((0,1),(0,2),(1,2)):
        w=mul(mul(mul(u[:,i],u[nxt[:,i],j]),inv(u[nxt[:,j],i])),inv(u[:,j]))
        ret.append(float(w[:,0].sum()))
    return B,A,sum(ret)
def logvac(B,A):
    assert np.max(abs(B-B.T))==0 and np.max(abs(A+A.T))==0
    L=cholesky(B,lower=True,check_finite=True)
    LL=np.kron(np.eye(2),L)
    C=solve_triangular(LL,solve_triangular(LL,A,lower=True).T,lower=True).T
    LC=cholesky(np.eye(6*sites)+zgemm(1.0,C,C,trans_b=2),lower=True)
    lB=4*np.log(np.diag(L)).sum() # spin multiplicity 2
    lPair=np.log(np.diag(LC).real).sum()
    return lB,lPair
G=np.eye(4)[(coords[sel,1]*2+coords[sel,2]+coords[sel,3])%4] # exact quaternion coordinate half-turns
UG=mul(mul(G[:,None],U),inv(G[nxt]))
B,A,P0=op(U); BG,AG,PG=op(UG)
D=np.diagonal(adjoint(G),axis1=1,axis2=2).flatten()
DS=np.tile(D,2)
assert np.max(abs(BG-D[:,None]*B*D[None,:]))<2e-14
assert np.max(abs(AG-DS[:,None]*A*DS[None,:]))<2e-14
x=np.array(logvac(B,A)); y=np.array(logvac(BG,AG)); assert max(abs(x-y))<1e-10 and abs(P0-PG)<1e-10
print(json.dumps(dict(field_raw_sha256=digest,timeslice=0,spatial_size=N,m=str(mass),kappa=str(1/(8+2*mass)),beta=8,
 plaquette_sum=P0,logdetB=x[0],logPair=x[1],logVacuumWithoutV=sum(x),logM00_unshifted=8*P0+sum(x),
 logM00_shifted=8*(P0-3*sites)+sum(x),max_gauge_delta=max(abs(x-y)),elapsed_sec=time.monotonic()-t),indent=2))
