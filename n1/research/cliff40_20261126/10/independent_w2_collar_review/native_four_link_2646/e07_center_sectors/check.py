import numpy as np, itertools, json, sys
from pathlib import Path
from hashlib import sha256
p=Path(sys.argv[1]); assert sha256(p.read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p.parent))
from wilson_gauge import geometry,walk,curvature,adjoint,PLANES
coords,fw,bw=geo=geometry(6); ids=np.flatnonzero(coords[:,0]==0)
local={i:j for j,i in enumerate(ids)}
edges=[(i,1) for i in ids if (coords[i,2]+coords[i,3])%2==0]
index={e:k for k,e in enumerate(edges)}
assert len(edges)==108
n=len(coords)
U=np.zeros((n,4,4)); U[...,0]=1
for x in ids:
 for a in (1,2,3):
  t=np.array([((19*x+5*a+7*j)%29-14)/40 for j in range(3)])
  U[x,a]=np.r_[(1-t@t)/(1+t@t),2*t/(1+t@t)]
nslots=len(edges)+1
A=np.zeros((nslots,len(ids),3,3))
B=np.zeros(len(edges));hits=0
for k,(d,e) in enumerate(PLANES[3:]):
 steps=[(d,1),(e,1),(d,-1),(e,-1)]
 for r in range(4):
  path=steps[r:]+steps[:r]
  q=walk(U,fw,bw,ids,path)
  x=ids.copy(); tag=np.zeros(len(ids),int)
  for a,sgn in path:
   if sgn==-1:x=bw[x,a]
   j=np.array([index.get((i,a),-1)+1 for i in x])
   assert not np.any((tag>0)&(j>0))
   tag+=j
   if sgn==1:x=fw[x,a]
  assert np.array_equal(x,ids)
  A[tag,np.arange(len(ids)),k]+=q[:,1:]/2
  hits+=np.count_nonzero(tag)
  if r==0: np.add.at(B,tag[tag>0]-1,8*q[tag>0,0])
assert hits==1728
assert np.max(abs(np.sum(A,axis=0)-curvature(U,geo)[0][ids,3:]))<4e-15
chosen=[0,17,47,88]; fixed=A.sum(axis=0)-A[1+np.array(chosen)].sum(axis=0)
amps=A[1+np.array(chosen)]
b=B[chosen]; m=np.tanh(b)
exact=np.sum((fixed+np.einsum('k,kxpa->xpa',m,amps))**2)+np.dot(1-m*m,np.sum(amps**2,axis=(1,2,3)))
As=adjoint(U)
sq=[]; ws=[]; margins=[];source_errors=[];weight_errors=[]
def W(U):
 return 8*sum(walk(U,fw,bw,ids,[(d,1),(e,1),(d,-1),(e,-1)])[:,0].sum() for d,e in PLANES[3:])
for signs in itertools.product((-1,1),repeat=len(chosen)):
 V=U.copy()
 for k,s in zip(chosen,signs):
  x,a=edges[k]; V[x,a]*=s
 assert np.array_equal(adjoint(V),As)
 native=curvature(V,geo)[0][ids,3:]
 source_errors.append(np.max(abs(native-fixed-np.einsum('k,kxpa->xpa',signs,amps))))
 sq.append(np.sum(native**2)); ws.append(W(V)); margins.append(np.dot(b,signs))
assert max(source_errors)<5e-15
weight_errors.extend(np.abs((np.asarray(ws)-ws[0])-(np.asarray(margins)-margins[0])))
assert max(weight_errors)<5e-12
w=np.exp(ws-max(ws)); ref=np.dot(w,sq)/sum(w)
assert abs(ref-exact)<1e-10
print(json.dumps({'original_spatial_links_flipped':len(edges),'odd_clover_leaf_instances':int(hits),'parity_reconstruction_max_abs':float(max(source_errors)),'true_wilson_log_ratio_max_abs':float(max(weight_errors)),'four_link_native_conditional_clover_check_abs':float(abs(ref-exact)),'method':'deterministic original nonflat N6 curvatures; no Fock or global angular evaluation'}))

