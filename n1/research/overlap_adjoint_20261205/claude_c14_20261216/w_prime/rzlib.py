# function library extracted verbatim from rz.py (same directory)
import numpy as np
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]]); gam=[s1,s2]; I2=np.eye(2)
def idx(x0,x1,n): return (x0%n)*n+(x1%n)
def wilson_X(U,n):  # H0 = Dw - 1
    X=np.zeros((2*n*n,2*n*n),complex)
    for x0 in range(n):
        for x1 in range(n):
            i=idx(x0,x1,n); X[2*i:2*i+2,2*i:2*i+2]+=I2
            for mu,(d0,d1) in enumerate([(1,0),(0,1)]):
                j=idx(x0+d0,x1+d1,n); u=U[mu][x0,x1]
                X[2*i:2*i+2,2*j:2*j+2]+=-0.5*(I2-gam[mu])*u
                X[2*j:2*j+2,2*i:2*i+2]+=-0.5*(I2+gam[mu])*np.conj(u)
    return X
def overlap(U,n,wantS=False):
    X=wilson_X(U,n); sgn=np.tile([1.,-1.],n*n)
    H=sgn[:,None]*X
    w,Z=np.linalg.eigh(H); hmin=np.min(np.abs(w)); del H
    Sg=(Z*np.sign(w))@Z.conj().T
    S=(Z*np.abs(w))@Z.conj().T if wantS else None; del Z
    D=0.5*sgn[:,None]*Sg; del Sg
    D[np.diag_indices_from(D)]+=0.5
    return D,hmin,S,X
def seam(U,n):
    U=[u.copy() for u in U]; U[0][n-1,:]*=-1; return U
def tree(U,n,l):
    T=np.ones((n,n),complex)
    for x0 in range(n):
        for x1 in range(n):
            r0,r1=(x0//l)*l,(x1//l)*l; t=1+0j
            for a in range(r0,x0): t*=U[0][a,r1]
            for b in range(r1,x1): t*=U[1][x0,b]
            T[x0,x1]=t
    return T
def blockQ(T,n,l):
    nc=n//l; Q=np.zeros((2*nc*nc,2*n*n),complex)
    for x0 in range(n):
        for x1 in range(n):
            I=idx(x0//l,x1//l,nc); j=idx(x0,x1,n); Q[2*I:2*I+2,2*j:2*j+2]=T[x0,x1]/l*I2
    return Q
def coarseU(U,n,l):
    nc=n//l; Ub=[np.ones((nc,nc),complex),np.ones((nc,nc),complex)]
    for X0 in range(nc):
        for X1 in range(nc):
            for a in range(l):
                Ub[0][X0,X1]*=U[0][l*X0+a,l*X1]; Ub[1][X0,X1]*=U[1][l*X0,l*X1+a]
    return Ub
def lassos(U,T,n,l):  # g_mu(y) * Ubar(X): returns per (mu,X) the array of T(y)U^(l)(y)conj(T(y')) over y in B(X)
    nc=n//l; G=[np.zeros((nc,nc,l*l),complex),np.zeros((nc,nc,l*l),complex)]
    for x0 in range(n):
        for x1 in range(n):
            for mu in (0,1):
                p=1+0j; y=[x0,x1]
                for a in range(l):
                    p*=U[mu][y[0]%n,y[1]%n]; y[mu]+=1
                G[mu][x0//l,x1//l,(x0%l)*l+(x1%l)]=T[x0,x1]*p*np.conj(T[y[0]%n,y[1]%n])
    return G
def applyT(U,n,mu,f,power=1):  # (T_mu f)(x) = U_mu(x) f(x+mu), applied 'power' times; f: (2n^2, k)
    k=f.shape[1]; g=f.reshape(n,n,2,k)
    for _ in range(power): g=U[mu][:,:,None,None]*np.roll(g,-1,mu)
    return g.reshape(2*n*n,k)
def plaq(U):
    return U[0]*np.roll(U[1],-1,0)*np.conj(np.roll(U[0],-1,1))*np.conj(U[1])
