import itertools, numpy as np
import scipy.sparse as sp
N=4
sites=list(itertools.product(range(N),repeat=4))
coords={x:i for i,x in enumerate(sites)}
p1=np.array([[0,1],[1,0]],complex)
p2=np.array([[0,-1j],[1j,0]],complex)
p3=np.diag([1,-1])
I=np.eye(2)
gam=[np.kron(p1,p1),np.kron(p1,p2),np.kron(p1,p3),np.kron(p2,I)]
rng=np.random.default_rng(9007)
H=sp.csr_matrix((len(sites)*12,)*2,dtype=complex)
for mu,g in enumerate(gam):
    entries=[]; rows=[]; cols=[]
    for i,x in enumerate(sites):
        y=list(x); y[mu]=(y[mu]+1)%N; j=coords[tuple(y)]
        rotation,_=np.linalg.qr(rng.normal(size=(3,3)))
        rotation[:,0]*=np.linalg.det(rotation)
        seam=-1 if mu==3 and x[mu]==N-1 else 1
        for c,d in itertools.product(range(3),repeat=2):
            rows.append(3*i+c);cols.append(3*j+d);entries.append(seam*rotation[c,d])
    T=sp.csr_matrix((entries,(rows,cols)),shape=(3*len(sites),)*2)
    H+=sp.kron((np.eye(4)-g)/2,T)+sp.kron((np.eye(4)+g)/2,T.getH())
S=(H+H.getH())/2; n=H.shape[0]; Id=sp.eye(n)
K=4*Id-S; a=4+.0003
D=a*Id-H; G=D.getH()@D
assert abs((K@K).diagonal().sum()/n-18)<1e-12
assert abs((K@G).diagonal().sum()/n-(4*a*a+4*a+16))<1e-12
print('PASS: random physical adjoint links, thermal seam, mixed Gram and K²')
