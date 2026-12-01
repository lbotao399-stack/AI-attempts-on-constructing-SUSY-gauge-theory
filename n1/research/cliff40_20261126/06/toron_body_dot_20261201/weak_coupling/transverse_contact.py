import numpy as np
from itertools import product
import sys

I2=np.eye(2)
pauli=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
g=[np.kron(pauli[0],pauli[0]),np.kron(pauli[0],pauli[1]),np.kron(pauli[0],pauli[2]),np.kron(pauli[2],I2)]
I=np.eye(4)
n=6
def solve(profile,m=1/2592):
    cur=0j
    for co in product(range(2),repeat=3):
        S=np.zeros((3,8,8),complex); S[0]=np.eye(8)
        for alias in product(range(3),repeat=3):
            p0,p2,p3=[np.pi*(2*(q+2*j)+(u==0))/6 for u,(q,j) in enumerate(zip(co,alias))]
            # D on x1 with spin. Taylor coefficients, not raw derivatives.
            D=np.zeros((3,24,24),complex)
            for x in range(6):
                row=slice(4*x,4*x+4)
                D[0,row,row]=(4+m)*I-sum(np.cos(p)*I-1j*np.sin(p)*g[u] for u,p in ((0,p0),(2,p2),(3,p3)))
                D[0,row,slice(4*((x+1)%6),4*((x+1)%6)+4)]=-(I-g[1])/2
                D[0,row,slice(4*((x-1)%6),4*((x-1)%6)+4)]=-(I+g[1])/2
                D[1,row,row]=2*profile[x]*(np.sin(p0)*I+1j*np.cos(p0)*g[0])
                D[2,row,row]=2*profile[x]**2*(np.cos(p0)*I-1j*np.sin(p0)*g[0])
            F=np.empty_like(D)
            F[0]=np.linalg.inv(D[0]); F[1]=-F[0]@D[1]@F[0]
            F[2]=-F[0]@(D[2]@F[0]+D[1]@F[1])
            cur+=2*np.trace(F[0]@D[2])+np.trace(F[1]@D[1])
            Q=np.zeros((3,8,24),complex)
            # q normalized 1/9, partial Fourier fine/coarse factor 1/sqrt(27).
            # With sqrt(3) absorbed into Q*, product Q G Q* is kept exactly.
            coeff=(1+2*np.cos(p2))*(1+2*np.cos(p3))/(9*np.sqrt(27))
            for c in range(2):
                center=(3*c)%6
                for dx in (-1,0,1):
                    x=(center+dx)%6
                    a,b=profile[center],profile[x]
                    Q[:,4*c:4*c+4,4*x:4*x+4]=np.array([1+2*np.cos(p0),-2*np.sin(p0)*(a+b),-2*np.cos(p0)*(a*a+b*b)])[:,None,None]*coeff*I
            for k in range(3):
                for a in range(k+1):
                    for b in range(k-a+1):S[k]+=Q[a]@F[b]@Q[k-a-b].conj().T
        G=np.linalg.inv(S[0])
        cur+=2*np.trace(G@S[2])-np.trace(G@S[1]@G@S[1])
    return cur

if __name__=='__main__':
    f=np.array([2,1,-1,-2,-1,1]); v=(-1)**np.arange(6)
    for r in (f,v,f+v,np.ones(6)):
        print(r,solve(r),flush=True)
