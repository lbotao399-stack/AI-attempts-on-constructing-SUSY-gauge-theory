"""Finite numerical check of shared two-color covariance envelope and stopping budget."""
import numpy as np
rng=np.random.default_rng(79082)
qbar=1.338;theta=.745
assert theta*qbar<1
for trial in range(500):
    n=8
    Ds=[rng.normal(size=(3,n)),rng.normal(size=(4,n))]
    Ds=[D/max(1,np.linalg.norm(D,2)) for D in Ds]
    Ks=[np.zeros((3,3)),np.zeros((4,4))]
    for k in range(8):
        X=rng.normal(size=(n,n));U,s,V=np.linalg.svd(X);M=U@np.diag(.9*s/s.max())@V
        Q=np.eye(n)-M@M.T
        assert np.linalg.eigvalsh(Q).min()>=-1e-10
        z=[rng.normal(size=(3,)),rng.normal(size=(4,))]
        h=[D.T@zz for D,zz in zip(Ds,z)]
        tot=h[0]+h[1]
        assert tot@Q@tot<=2*sum(x@Q@x for x in h)+1e-9
        for j in range(2):
            D=Ds[j]
            Ks[j]+=2*qbar*D@Q@D.T
            Ds[j]=D@M
            assert np.linalg.eigvalsh(Ks[j]+2*qbar*Ds[j]@Ds[j].T).max()<=2*qbar+1e-8
    for V in Ks:
        eig=np.linalg.eigvalsh(np.eye(V.shape[0])-(theta/2)*V)
        assert eig.min()>=1-theta*qbar-1e-8>0
print("PASS 500 shared two-color conditional covariance budget examples.")
print("Does not prove genuine two-color source registration, temporal H support/lifetime or mass-degree extraction.")
