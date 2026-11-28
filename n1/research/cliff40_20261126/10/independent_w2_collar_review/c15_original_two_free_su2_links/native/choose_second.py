from pathlib import Path
src=Path('check_native_six_rhs.py').read_text().split('def model(k):')[0]
exec(compile(src,'<native roster>','exec'))
data=np.load("physical_compressed.npz");V=data['V'];Z=data['Z']
def mm(a,b):return np.einsum('ij,jk->ik',a,b,optimize=False)
p3=np.stack((minus,plus))
P0=np.block([[np.kron(minus[1],np.eye(3)),np.zeros((12,12))],[np.zeros((12,12)),np.kron(plus[1],np.eye(3))]])
best=[]
for a in range(4):
 for x in xs:
  if x[a]%3!=1:continue
  i=ix(x);j=dest[a,i]
  # avoid actual fitted nonidentity intercell links, and original anchor temporal T sheet.
  if a==0 and x[0]==1 or (tuple(x),a) in [((0,1,0,0),1),((0,1,1,0),1)]:continue
  m,p=np.kron(minus[a],np.eye(3)),np.kron(plus[a],np.eye(3))
  P=np.block([[m,np.zeros((12,12))],[np.zeros((12,12)),p]])
  R=np.eye(24)-P
  t=np.linalg.norm(mm(R,Z[[i,j]].reshape(24,6)),'fro')
  o=np.linalg.norm(mm(R,mm(V[[i,j]].reshape(24,24),P0)),'fro')
  best.append((t+o,t,o,tuple(x),a))
for q in sorted(best)[:12]:print(q)
