"""Exact modular checks of AP fermion Hessian on four spatial source profiles."""
import numpy as np
from itertools import product
from transverse_contact import g as gammas
from verify_toron_hessian import compute

def solve(P,profile):
    inv=lambda a:pow(int(a)%P,-1,P)
    g0=next(a for a in range(2,P) if pow(a,(P-1)//2,P)!=1 and pow(a,(P-1)//3,P)!=1)
    z=pow(g0,(P-1)//12,P); ii=pow(g0,(P-1)//4,P)
    CS=[(pow(z,k,P)+pow(z,-k,P))*inv(2)%P for k in range(12)]
    SN=[(pow(z,k,P)-pow(z,-k,P))*inv(2*ii)%P for k in range(12)]
    g=[(A.real.astype(np.int64)+ii*A.imag.astype(np.int64))%P for A in gammas]
    I=np.eye(4,dtype=np.int64)
    def mm(a,b):return (a@b)%P
    def matinv(M):
        n=M.shape[0]
        A=np.concatenate((M,np.eye(n,dtype=np.int64)),axis=1)%P
        for v in range(n):
            ix=next(x for x in range(v,n) if A[x,v])
            A[[v,ix]]=A[[ix,v]]
            A[v]=A[v]*inv(A[v,v])%P
            cf=A[:,v].copy(); cf[v]=0
            A=(A-cf[:,None]*A[v])%P
        assert np.array_equal(A[:,:n],np.eye(n,dtype=np.int64))
        return A[:,n:]
    total=0
    for co in product(range(2),repeat=3):
        S=np.zeros((3,8,8),np.int64); S[0]=np.eye(8,dtype=np.int64)
        for alias in product(range(3),repeat=3):
            k0,k2,k3=[2*(q+2*j)+(u==0) for u,(q,j) in enumerate(zip(co,alias))]
            D=np.zeros((3,24,24),np.int64)
            for x in range(6):
                row=slice(4*x,4*x+4)
                D[0,row,row]=(4+inv(2592))*I-sum(CS[k]*I-ii*SN[k]*g[u] for u,k in ((0,k0),(2,k2),(3,k3)))
                D[0,row,slice(4*((x+1)%6),4*((x+1)%6)+4)]=-(I-g[1])*inv(2)
                D[0,row,slice(4*((x-1)%6),4*((x-1)%6)+4)]=-(I+g[1])*inv(2)
                D[1,row,row]=2*profile[x]*(SN[k0]*I+ii*CS[k0]*g[0])
                D[2,row,row]=2*profile[x]**2*(CS[k0]*I-ii*SN[k0]*g[0])
            D%=P
            F=np.empty_like(D)
            F[0]=matinv(D[0]); F[1]=(-mm(mm(F[0],D[1]),F[0]))%P
            F[2]=(-mm(F[0],(mm(D[2],F[0])+mm(D[1],F[1]))%P))%P
            total=(total+2*np.trace(mm(F[0],D[2]))+np.trace(mm(F[1],D[1])))%P
            Q=np.zeros((3,8,24),np.int64)
            coeff=(1+2*CS[k2])*(1+2*CS[k3])
            for c in range(2):
                center=(3*c)%6
                for dx in (-1,0,1):
                    x=(center+dx)%6
                    a,b=profile[center],profile[x]
                    Q[:,4*c:4*c+4,4*x:4*x+4]=(np.array([1+2*CS[k0],-2*SN[k0]*(a+b),-2*CS[k0]*(a*a+b*b)])[:,None,None]*(coeff%P)*I)%P
            for k in range(3):
                for a in range(k+1):
                    for b in range(k-a+1):
                        S[k]=(S[k]+inv(2187)*mm(mm(Q[a],F[b]),Q[k-a-b].T))%P
        G=matinv(S[0]); A=mm(G,S[1])
        total=(total+2*np.trace(mm(G,S[2]))-np.trace(mm(A,A)))%P
    return int(total)

if __name__=='__main__':
    f=np.array([2,1,-1,-2,-1,1]); v=(-1)**np.arange(6)
    for P in (1201,2089,4297):
        out=[solve(P,r) for r in (f,v,f+v,np.ones(6,dtype=np.int64))]
        assert out[-1]==4*compute(P)[1][1]%P
        print(P,*out,flush=True)
