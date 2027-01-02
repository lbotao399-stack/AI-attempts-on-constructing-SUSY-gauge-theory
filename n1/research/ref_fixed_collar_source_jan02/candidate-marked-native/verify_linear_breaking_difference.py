"""Exact linearized literal Step24 rearrangement on doubled periodic gauges and AP fermions.
Compare integer/Gaussian numerators separately for D_flat lambda=(lambda+W lambda/sqrt13)/2
at N=2. At N=4 use arbitrary two-component D response, since cancellation identity is algebraic
in D minus its known first-moment approximation. Real-space only.
"""
import numpy as np
from itertools import product
exec(open('verify_flat_constant_fierz.py').read().split('checks=0')[0])
g=[np.array(x,dtype=complex) for x in g]
rng=np.random.default_rng(20270102)
def rt(A,i,d=1):return np.roll(A,-d,axis=i)
def ft(A,i,d=1,ap=True):
    # AP seam positive link at x_i=N/2; its backward starts at N/2+1.
    if abs(d)>1:
        z=A
        for _ in range(abs(d)):z=ft(z,i,1 if d>0 else -1,ap)
        return z
    z=rt(A,i,d).copy()
    if ap:
        ix=[slice(None)]*z.ndim
        ix[i]=(z.shape[i]//2 if d==1 else (z.shape[i]//2+1)%z.shape[i])
        z[tuple(ix)]*=-1
    return z
def spin(M,lam):return np.einsum('ab,...bc->...ac',M,lam)
def mul(F,M,lam):return np.einsum('...c,...ac->...a',F,spin(M,lam))
def check(N):
    A=rng.integers(-2,3,(4,2*N,2*N,2*N,2*N,3))
    lam=rng.integers(-2,3,(N,N,N,N,4,3))+1j*rng.integers(-2,3,(N,N,N,N,4,3))
    sl=(slice(1,None,2),)*4+(slice(None),)
    f={(i,j):rt(A[j],i)-A[j]-(rt(A[i],j)-A[i]) for i,j in product(range(4),repeat=2)}
    # Independent linear oriented plaquette formula.
    for i,j in product(range(4),repeat=2):
        assert np.array_equal(f[i,j], A[i]+rt(A[j],i)-rt(A[i],j)-A[j])
    for r,s,m in product(range(4),repeat=3):
        assert not np.any(rt(f[r,s],m)-f[r,s]+rt(f[s,m],r)-f[s,m]+rt(f[m,r],s)-f[m,r])
    # D numerator in Q(i)+Q(i)/sqrt13, 2 D lambda = d0+d1/sqrt13.
    # N=2 true W from literal Wilson formula H²=13.
    W=-lam.copy()
    for i in range(4):
        tp=ft(lam,i);tm=ft(lam,i,-1)
        # multiply 2 then divide exact Gaussian integers
        W+=lam-(tp+tm)/2+spin(g[i],(tp-tm)/2)
    if N==2:
        d0,d1=lam,W
    else:
        d0,d1=2*lam+W,W-2*lam # arbitrary to check algebra independent of operator
    mom=sum(spin(g[i],ft(lam,i)-lam) for i in range(4))
    # 4 X1/beta from direct source, component free of sqrt and coefficient of 1/sqrt13
    shape=lam.shape[:-1]
    direct0=np.zeros(shape,complex);direct1=np.zeros(shape,complex)
    rhs0=np.zeros(shape,complex);rhs1=np.zeros(shape,complex)
    for m,n in product(range(4),repeat=2):
        direct0+=4*mul((f[m,n]-rt(f[m,n],n,-1))[sl],g[m],lam)
    for r,s in product(range(4),repeat=2):
        F=f[r,s][sl]
        direct0+=mul(F,g[r]@g[s],d0)
        direct1+=mul(F,g[r]@g[s],d1)
        rhs0+=mul(F,g[r]@g[s],d0-mom)
        rhs1+=mul(F,g[r]@g[s],d1)
        for m in range(4):
            M=g[r]@g[s]@g[m]
            Fm=rt(f[r,s],m,-2)[sl]
            # Direct current difference uses ordinary periodic raw generator at x-e.
            direct0-=mul(F,M,lam)-mul(Fm,M,ft(lam,m,-1,False))
            # fermionic difference, mixed, seam and second gauge difference.
            rhs0+=mul(F,M,ft(lam,m)-2*lam+ft(lam,m,-1))
            rhs0+=mul(F-Fm,M,lam-ft(lam,m,-1))
            rhs0+=mul((f[r,s]-2*rt(f[r,s],m,-1)+rt(f[r,s],m,-2))[sl],M,lam)
            rhs0+=mul(Fm,M,ft(lam,m,-1,False)-ft(lam,m,-1))
            if len({r,s,m})==3:
                # R^-1 delta^+² = R f -2 f +R^-1 f
                rhs0+=2*mul((rt(f[r,s],m)-2*f[r,s]+rt(f[r,s],m,-1))[sl],M,lam)
    assert np.array_equal(direct0,rhs0),np.max(np.abs(direct0-rhs0))
    assert np.array_equal(direct1,rhs1)
    print('PASS N',N,'all sites, alpha, separate integer numerators',2*N**4*4)
for N in (2,4):
    for _ in range(3):check(N)
