"""Small witness from retained raw Fréchet source columns, and independent direct Wick."""
import numpy as np,json,hashlib
from pathlib import Path
import bridge as B,anomaly_readers as A,charge_neutral_readers as C
z=np.load('frechet_geodesic_944872.npz',allow_pickle=False);sh=tuple(map(int,z['shape']));g=B.Geometry(sh);orig=list(map(tuple,z['origins']));i={x:n for n,x in enumerate(orig)}
Q=z['Q'];O=np.einsum('aij,lbji->lab',B.S,Q[:,None]@B.S@Q.conj().transpose(0,2,1)[:,None]).real/2
Oo=np.array([np.kron(B.I4,a) for a in O]);p=np.array(z['Pprime']);f=np.array(z['Pflat'])
pairs=[(tuple((j+k)%n for j,k,n in zip(y,off,sh)),y,off) for y in C.ORIGINS for off in C.OFFSETS]
def native(M,x,y):return Oo[g.idx[x]]@M[g.idx[x],:,i[y],:]@Oo[g.idx[y]].T
out=dict(shape=z['shape'],origins=z['origins'],pairs=np.array([(x,y) for x,y,off in pairs]),offsets=np.array([off for x,y,off in pairs]))
for label,M in [('prime',p),('flat',f)]:
 out[label+'_cross']=np.array([native(M,x,y) for x,y,_ in pairs]);out[label+'_local']=np.array([native(M,x,x) for x in orig])
np.savez_compressed('frechet_geodesic_944872_compact.npz',**out)
# Audit from the compact arrays alone: direct unrestricted bilinear Wick vs Clifford w projection.
d=np.load('frechet_geodesic_944872_compact.npz',allow_pickle=False)
G5=np.diag([1,1,-1,-1]);CM=-A.CI;BA=np.array([CM@g@G5 for g in B.G]);Bp=CM@(np.eye(4)+G5)/2;Bm=CM@(np.eye(4)-G5)/2
ax=np.array([np.kron(a,np.eye(3)) for a in BA]);ma=np.kron(Bp,np.eye(3));mb=np.kron(Bm,np.eye(3))
def K(a,b,M):return -.5*np.einsum('ij,kl,ik,jl->',a,b,M,M,optimize=True)
def local(M):return .5*np.einsum('mij,ij->m',ax,M)
errs=[];tot=[];old=json.load(open('frechet_geodesic_944872.jsonl'))
for k,((x,y),M,M0) in enumerate(zip(d['pairs'],d['prime_cross'],d['flat_cross'])):
 mx=d['prime_local'][i[tuple(x)]];my=d['prime_local'][i[tuple(y)]]
 axx=local(mx);axy=local(my);ls=axx@axy;fc=sum(K(a,a,M) for a in ax)+2*(K(ma,mb,M)+K(mb,ma,M))
 m=M.reshape(4,3,4,3).transpose(1,3,0,2);w=-np.einsum('mij,abji->abm',G5@B.G,m@A.CI)/4
 m0=M0.reshape(4,3,4,3).transpose(1,3,0,2);w0=-np.einsum('mij,abji->abm',G5@B.G,m0@A.CI)/4
 assert np.max(abs(w0))<1e-14
 ref=old['profiles'][k]['derivative']
 def un(v):return np.asarray(v['real'])+1j*np.asarray(v['imag'])
 errs.append([abs(fc-un(ref['Fcross'])),abs(ls-un(ref['axial_local_product'])),np.max(abs(w-un(ref['w']))),np.max(abs(axx-un(ref['axial_singleton_x'])))])
 tot.append([fc,ls,8*np.sum(w*w)])
print(json.dumps(dict(archive_sha=hashlib.sha256(Path('frechet_geodesic_944872_compact.npz').read_bytes()).hexdigest(),maxerr=np.max(errs,axis=0).tolist(),aggregate=[[x.real,x.imag] for x in np.sum(tot,axis=0)])))
