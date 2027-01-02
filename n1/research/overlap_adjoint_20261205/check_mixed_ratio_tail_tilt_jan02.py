"""Finite correlated Gaussian checks of the joint ratio/tail tilt formula."""
import numpy as np
from itertools import product
from math import exp


def main():
    rng = np.random.default_rng(20270102)
    ntest=0
    for rho, power, q in product([0., .2, .7, .97], [.25,.5,.75], range(1,5)):
        n=12
        # Correlated block covariance, maximum eigenvalue bounded by K.
        C = np.fromfunction(lambda i,j: rho**np.abs(i-j), (n,n))
        K = np.max(np.sum(np.abs(C),axis=1))
        Csqrt = np.linalg.cholesky(C)
        k=2; nr=8
        rows=rng.integers(0,4,(nr,2))
        b=np.full(nr,(1/(64*K*k*nr))**(1/power))
        u=b**power
        M=np.zeros(n)
        for (i,j),w in zip(rows,u):
            M[3*i:3*i+3]+=w; M[3*j:3*j+3]+=w
        M=np.diag(M)
        assert np.linalg.norm(M,2)<=1/(32*K*k)
        pt=np.diag([float(i//3<q) for i in range(n)])
        lam=1/(32*K)
        D=k*M+lam*pt
        eig=np.linalg.eigvalsh(2*Csqrt.T@D@Csqrt)
        assert max(eig)<=1/8+1e-14 and min(eig)>=-1e-14
        lmgf=-.5*np.log1p(-eig).sum()
        assert lmgf<=2*K*np.trace(D)+1e-14
        ct=Csqrt@np.linalg.inv(np.eye(n)-2*Csqrt.T@D@Csqrt)@Csqrt.T
        assert max(np.linalg.eigvalsh(ct))<=(8/7)*K+1e-12
        for d in range(1,5):
            for x in [0.1,1.,2.,5.,20.]:
                beta=b[0]; z=u[0]*x
                lhs=(beta*x)**d*exp(beta*x)
                rhs=(d**d)*beta**(1-power)*exp(2*z)
                assert lhs<=rhs
        ntest+=1
    print(f'PASS: {ntest} correlated Gaussian tilt cases including coincident endpoints; fixed-order pointwise envelopes.')

if __name__=='__main__': main()
