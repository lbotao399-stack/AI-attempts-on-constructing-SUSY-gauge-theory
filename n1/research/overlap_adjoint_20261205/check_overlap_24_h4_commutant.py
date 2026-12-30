import numpy as np,itertools as I
pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);E=np.eye(2);Z=np.zeros((2,2));G=[np.block([[Z,-1j*s],[1j*s,Z]]) for s in pauli]+[np.block([[Z,E],[E,Z]])]
planes=list(I.combinations(range(4),2));gens=[]
for m,n in planes:
 U=np.eye(4)+G[m]@G[n]
 # U gamma_m U^-1 = -gamma_n, U gamma_n U^-1=gamma_m
 R=np.eye(4,dtype=int); R[m,m]=R[n,n]=0; R[m,n]=1;R[n,m]=-1
 for j in range(4):assert np.max(abs(U@G[j]@U.conj().T/2-sum(R[k,j]*G[k] for k in range(4))))<1e-14
 W=np.array([[R[i,k]*R[j,l]-R[i,l]*R[j,k] for k,l in planes] for i,j in planes])
 gens.append(np.kron(W,U))
def rankmod(A,p):
 a=A.copy()%p;i=0
 for j in range(a.shape[1]):
  h=np.where(a[i:,j])[0]
  if not len(h):continue
  h=h[0]+i;a[[h,i]]=a[[i,h]];a[i]=a[i]*pow(int(a[i,j]),-1,p)%p
  a[i+1:]=(a[i+1:]-a[i+1:,j,None]*a[i])%p;i+=1
  if i==a.shape[0]:break
 return i
for chir in (0,1):
 slots=[4*j+2*chir+k for j in range(6) for k in range(2)];g=[x[np.ix_(slots,slots)] for x in gens];eye=np.eye(12)
 # row-major flatten X, XP-PX
 M=np.concatenate([np.kron(eye,x.T)-np.kron(x,eye) for x in g])
 assert np.array_equal(M.real,np.rint(M.real)) and np.array_equal(M.imag,np.rint(M.imag))
 for p in (1009,1013):
  imag=next(k for k in range(p) if k*k%p==p-1)
  mr=np.rint(M.real).astype('int64');mi=np.rint(M.imag).astype('int64');rank=rankmod(mr+imag*mi,p)
  print('chir',chir,'mod',p,'rank',rank,'commutant upper dimension',144-rank)
