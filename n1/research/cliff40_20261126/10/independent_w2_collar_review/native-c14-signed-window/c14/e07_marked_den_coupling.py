from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256
import json,sys
import numpy as np
import e07_homogeneous_control as A
from e07_s3_directed import residual
pin={'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d','wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'}
assert all(sha256((Path(sys.argv[1])/p).read_bytes()).hexdigest()==h for p,h in pin.items())
case=2;geo,ts=A.geo,A.ts; V=216;N=6; nv=15552
eps=F(1,200)
U=np.zeros((6,4,4));U[:,:,0]=1; U[:,1]=A.quat(1,eps);U[:,2]=A.quat(2,eps);U[case,1]=A.quat(1,-eps)
R=A.adjoint(U); PP=A.PP
I=np.array([1.,0.,0.,0.])
site=lambda x:np.ravel_multi_index(tuple(x),(6,)*4)
ports=json.loads(Path('e07_outer_anisotropic_ports.json').read_text())
active=[(tuple(x),a) for x,a in ports['active']]
decode=lambda a:[(tuple(x),i)for x,i in a]
q,c,e,b=decode(ports['true_marked_plaquette'])
assert [q,c,e,b]==[((5,0,0,0),0),((0,0,0,0),3),((5,0,0,1),0),((5,0,0,0),3)]
assert all(a in active for a in [q]) and e not in active
pairs=lambda edges:[v for x,a in edges for v in (site(x),geo[1][site(x),a])]
Ai=pairs(active);Pi=pairs([q,e]);fi=pairs([((5,0,0,0),1)])
assert len(set(Ai))==18 and len(set(Pi))==4
assert len(set(pairs([e]))&set(Ai))==0
assert Pi==[site(v) for v in [(5,0,0,0),(0,0,0,0),(5,0,0,1),(0,0,0,1)]]
sites=sorted(set(Ai+Pi+fi));flat=lambda ss:np.concatenate([np.arange(12*v,12*v+12)for v in ss])
didx=flat(sites);fidx=np.array([list(didx).index(z) for z in flat(fi)])
rhs=np.eye(72)[:,np.concatenate([np.arange(12*(j//216),12*(j//216)+12)for j in sites])]
roots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
out=np.zeros((6,6,6,72,len(didx)),complex)
def mm(a,b):return np.einsum('...ij,...jk->...ik',a,b,optimize=False)
for k in product(range(6),repeat=3):
 mat=np.eye(72,dtype=complex)*4; ph=roots[list(k)]
 for t in range(6):
  J=slice(12*t,12*t+12)
  for a in (1,2,3):
   mat[J,J]-=ph[a-1]*np.kron(PP[2*a],R[t,a])+ph[a-1].conjugate()*np.kron(PP[2*a+1],R[t,a].T)
  t2=(t+1)%6;K=slice(12*t2,12*t2+12);sg=-1 if t==5 else 1
  mat[J,K]-=sg*np.kron(PP[0],R[t,0]);mat[K,J]-=sg*np.kron(PP[1],R[t,0].T)
 pht=[roots[sum(i*j for i,j in zip(k,np.unravel_index(s,(6,)*4)[1:]))%6].conjugate()for s in sites]
 out[k]=np.linalg.solve(mat,rhs)*np.repeat(pht,12)
base=np.fft.ifftn(out,axes=(0,1,2)).reshape(V,6,12,len(didx)).transpose(1,0,2,3).reshape(nv,len(didx))
def E(a,d):
 ret=np.zeros((24,24),complex);ret[:12,12:]=-np.kron(PP[2*a],d);ret[12:,:12]=-np.kron(PP[2*a+1],d.T);return ret
ef=E(1,A.adjoint(A.quat(1,-eps))-A.adjoint(A.quat(1,eps)))
H=base-mm(base[:,fidx],np.linalg.solve(np.eye(24)+mm(ef,base[flat(fi)][:,fidx]),mm(ef,base[flat(fi)])))
ns={}
exec(Path('e07_s3_directed.py').read_text().split('def residual')[0].replace('nxt,prv=geo[1:];',f'field[{fi[0]},1]=2; nxt,prv=geo[1:];'),ns)
ro,_=ns['exact_tables'](0,geo)
for k,j in enumerate(sites):
 rr=np.zeros((nv,12),complex); rr[12*j:12*j+12]=np.eye(12)
 residual(H[:,12*k:12*k+12].reshape(1296,4,3,12),ro,geo,PP,0.,rr.reshape(1296,4,3,12))
def get(s,t):return H[flat(s)][:,[list(didx).index(z)for z in flat(t)]]
# Full endpoint cross geometry may be larger than spin-projected ports; using it only on cross arms.
def up(M):
 gg=mm(M.conj().T,M)
 return np.sqrt(np.linalg.norm(gg,ord=np.inf))+2e-9
vals=[up(get(a,b))for a,b in ((Pi,Pi),(Pi,Ai),(Ai,Pi))]
print('full original AP port bounds P48←P48, P48←A216, A216←P48:',vals)
padded=[F(int(np.ceil(x*1000)),1000)for x in vals]
gp=padded[0]+padded[1]*F(2)/(1-F('.29')*2)*padded[2]
assert gp<F(5)
print('all-nine Haar frozen inverse P compression via full literal cross arms',float(gp))
Path('e07_marked_den_port.json').write_text(json.dumps(dict(native_sha=pin,e=e,q=q,rank_port=48,rows=len(didx),outward_endpoint_bounds=list(map(str,padded)),all_active_port_inverse_upper=str(gp)),indent=2))
# Recompute the complete physical 108x108 Wilson projected connector rather
# than trusting the previously measured .29. Columns all orthonormal.
from scipy.linalg import block_diag
def bas(P):
 ev,u=np.linalg.eigh(P);v=u[:,ev>.5]
 assert v.shape==(4,2) and np.max(np.abs(mm(P,v)-v))<3e-15
 return np.kron(v,np.eye(3))
L=block_diag(*[bas(PP[2*a+h])for x,a in active for h in (0,1)])
R=block_diag(*[bas(PP[2*a+h])for x,a in active for h in (1,0)])
Rt=R.conj().T;Lt=L.conj().T
short=mm(mm(Rt,get(Ai,Ai)),L)
ac=up(short);print('independently checked exact Wilson rank-108 projected connector norm upper',ac)
assert ac<.044
cx=up(mm(get(Pi,Ai),L)); cy=up(mm(Rt,get(Ai,Pi)))
print('tight actually projected cross arms',cx,cy)
def upper(x):return F(int(np.ceil(x*1000)),1000)
gp=upper(vals[0])+upper(cx)*F(2)/(1-2*F('.044'))*upper(cy)
print('tight all-nine P bound',float(gp))
assert gp<F('.55')
Path('e07_marked_den_port.json').write_text(json.dumps(dict(native_sha=pin,e=e,q=q,rank_port=48,rows=len(didx),outward_endpoint_bounds=list(map(str,map(upper,[vals[0],cx,cy]))),all_active_proj_G0_upper='.044',all_active_port_inverse_upper=str(gp)),indent=2))
# At one native nonflat nine-link node, compute compressed Schur Pf ratio
# for genuine paired marked-link displacements. Not substituted for Haar.
def qmul(x,y):
 return np.r_[x[0]*y[0]-np.dot(x[1:],y[1:]),x[0]*y[1:]+y[0]*x[1:]+np.cross(x[1:],y[1:])]
def E2(a,x,z):
 return (-1 if a==0 else 1)*E(a,A.adjoint(z)-A.adjoint(x))
# Both temporal edges e and q are on actual t=5 AP seam and have disjoint supports.
node={edge:A.quat(i%3+1,F(i+1,37))for i,edge in enumerate(active)}
conj=np.array([1.,1.,-1.,-1.])
def rho(node,mat):
 abc=block_diag(*[E2(a,I,node[(x,a)])for x,a in active])
 ah=mm(mm(Lt,abc),R)
 assert np.max(np.abs(mm(mm(L,ah),Rt)-abc))<1e-14
 gp_actual=get(Pi,Pi)-mm(mm(get(Pi,Ai),L),np.linalg.solve(np.eye(108)+mm(ah,short),mm(mm(ah,Rt),get(Ai,Pi))))
 assert up(gp_actual)<float(gp)
 return gp_actual
def logpf(M):
 q,r=np.linalg.qr(M);d=q.conj().T
 assert np.max(np.abs(mm(q,r)-M))<1e-13 and np.max(np.abs(mm(d,q)-np.eye(len(M))))<1e-13
 assert all(np.abs(np.diag(r))>.9)
 return .5*np.sum(np.log(np.abs(np.diag(r))))
for tau in [.001,-.001]:
 rot=A.quat(2,F(str(tau))); w=node[q]; qp=qmul(w,rot)
 v=block_diag(E2(0,w,qp),E2(0,I,rot));assert np.linalg.norm(v,ord=2)<4.00001*abs(tau)
 log=logpf(np.eye(48)+mm(rho(node,None),v))
 rc={ed:z*conj for ed,z in node.items()}; rr=rot*conj; wr=rc[q]
 vr=block_diag(E2(0,wr,qmul(wr,rr)),E2(0,I,rr))
 lk=logpf(np.eye(48)+mm(rho(rc,None),vr))
 assert abs(log-lk)<1e-13 and abs(log)<.025
 print('paired actual full point Schur Pf logratio (Cayley tau)',tau,log,lk)
