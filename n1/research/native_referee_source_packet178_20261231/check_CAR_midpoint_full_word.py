import numpy as np,itertools
# All entries are Gaussian integers here, exact within machine integer range.
def act(n,p,i):
 A=np.zeros((1<<n,1<<n),complex)
 for r in range(1<<n):
  if ((r>>i)&1)!=p:
   A[r^(1<<i),r]=(-1)**((r&((1<<i)-1)).bit_count())
 return A
checks=0
def eq(a,b):
 global checks
 assert np.array_equal(a,b)
 checks+=1
n=2; d=1<<n; z=np.zeros((d,d),complex)
K=np.diag([(-1)**r.bit_count() for r in range(d)])
L={(p,i):-1j*K@act(n,p,i) for p in [0,1] for i in range(n)}
def side(b,p,i,M):
 if b==0:return L[p,i]@M
 return (-1j if p else 1j)*K@M@act(n,p,i)
def apply_word(w,M):
 for b,p,i in reversed(w):M=side(b,p,i,M)
 return M
def lower(w):
 M=np.eye(d,dtype=complex)
 for p,i in reversed(w):M=L[p,i]@M
 return M
for r in range(d):
 phys_r=r|(((d-1)^r)<<n)
 vac=np.eye(1<<(2*n),dtype=complex)[:,phys_r]
 native_vac=np.eye(d,dtype=complex)[:,r:r+1]@np.eye(d,dtype=complex)[r:r+1,:]
 P=[];N=[]
 for mask in range(1<<(2*n)):
  v=vac.copy();M=native_vac.copy()
  for j in reversed(range(2*n)):
   if mask>>j&1:
    p=1-(phys_r>>j&1); v=act(2*n,p,j)@v;M=side(j//n,p,j%n,M)
  P.append(v);N.append(M.flatten())
 P=np.stack(P,axis=1);N=np.stack(N,axis=1)
 eq(P.conj().T@P,np.eye(d*d));eq(N.conj().T@N,np.eye(d*d))
 U=N@P.conj().T
 for j in range(2*n):
  for p in [0,1]:
   S=np.stack([side(j//n,p,j%n,np.eye(d*d,dtype=complex)[:,i].reshape(d,d)).flatten() for i in range(d*d)],axis=1)
   eq(U@act(2*n,p,j),S@U)
 # all ordered words through four letters including repeats, with actual reflected phase.
 pool=list(itertools.product([0,1],range(n)))
 for k in range(5):
  for w in itertools.product(pool,repeat=k):
   for a,b in itertools.product(range(d),repeat=2):
    M=np.zeros((d,d),complex); M[a,b]=1
    v=(a.bit_count()+b.bit_count())%2
    phase=(1j**(k+k%2))*(-1)**sum(p for p,i in w)
    actual=phase*apply_word([(1,1-p,i) for p,i in w],M)
    expected=(1 if k%2==0 else (-1)**(1+v))*M@lower(w).conj().T
    eq(actual,expected)
    if v==k%2:eq(actual,M@lower(w).conj().T)
print('PASS',checks,'exact CAR intertwiner and physical reflected ordered word identities')
