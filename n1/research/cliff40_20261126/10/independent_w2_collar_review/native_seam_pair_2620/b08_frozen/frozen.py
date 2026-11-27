from fractions import Fraction as F
from math import factorial
from functools import lru_cache
from face import source,arms,deck,gp
from math import sqrt
from os import environ
from scipy.linalg import lu_factor,lu_solve
import numpy as np
# Machin bounds, exact alternating arctan remainders.
def atan(x,n=40):
    z=sum((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n))
    e=x**(2*n+1)/F(2*n+1)
    return z,z+e if n%2==0 else z-e
lo5,hi5=atan(F(1,5)); lo239,hi239=atan(F(1,239))
pi0,pi1=16*lo5-4*hi239,16*hi5-4*lo239
assert pi0<pi1 and pi1-pi0<F(1,10**50)
old0,old1=pi0,pi1
T=10**30
pi0,pi1=F(int(old0*T),T),F(int(old1*T)+1,T)
assert pi0<old0<old1<pi1
@lru_cache(None)
def trig(a,odd):
    a=(F(a)+1)%2-1
    x=a*pi0
    n=40
    s=sum((-1)**k*x**(2*k+odd)/factorial(2*k+odd) for k in range(n))
    e=abs(x)**(2*n+odd)/factorial(2*n+odd)+abs(a)*(pi1-pi0)
    # Degree <=79 cosine/sine truncated Taylor point; alternating decreasing tail.
    y=float(s)
    assert abs(F.from_float(y)-s)+e<F(1,10**15)
    return y
N=36
axes=[list(F(2*j+1,N) for j in range(N//2))]+[list(F(2*j,N) for j in range(1+N//2))]*3
wt=[[2]*(N//2)]+[[1]+[2]*(N//2-1)+[1]]*3
def grids(fn):
    return np.meshgrid(*(np.array([fn(x,i) for x in a]) for i,a in enumerate(axes)),indexing="ij",sparse=True)
cs=grids(lambda p,i:trig(p,0)); sn=grids(lambda p,i:trig(p,1))
wg=np.meshgrid(*(np.array(w,dtype=np.int64) for w in wt),indexing="ij",sparse=True)
weight=wg[0]*wg[1]*wg[2]*wg[3]
assert weight.sum()==N**4
mass=F(environ.get("B08_M","0"))
assert abs(mass)<=F(1,20155392)
D=(4+float(mass))-cs[0]-cs[1]-cs[2]-cs[3]
d=D*D+sn[0]**2+sn[1]**2+sn[2]**2+sn[3]**2

def psum(z):
    v=np.ravel(z)
    while len(v)>1:
        if len(v)%2:v=np.concatenate([v,[0.]])
        v=v[::2]+v[1::2]
    return v[0]
@lru_cache(None)
def kernel(delta):
    c=grids(lambda p,i:trig(p*delta[i],0)); ss=grids(lambda p,i:trig(p*delta[i],1))
    cc=[psum(weight*D*c[0]*c[1]*c[2]*c[3]/d)/N**4]
    for i in range(4):
        z=weight*sn[i]*ss[i]
        for j in range(4):
            if i!=j:z=z*c[j]
        cc.append(psum(z/d)/N**4)
    return cc
lo=d-5e-13
assert np.min(lo)>1/325 and psum(weight/(lo*lo))/N**4<.9
I4=np.eye(4);I12=np.eye(12);I3=np.eye(3)
P=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
gm=[np.diag([1,1,-1,-1])]+[np.block([[np.zeros((2,2)),1j*p],[-1j*p,np.zeros((2,2))]]) for p in P]
gs=[I4]+gm
coords=[(35,1,0,0),(0,1,0,0),(11,0,0,0),(11,1,0,0),(12,0,0,0),(12,1,0,0),(35,18,18,18),(0,18,18,18)]
point=(0,0,0,0)
@lru_cache(None)
def block(x,y):
    dt=(x[0]-y[0]+18)%36-18
    pha=(-1)**(((x[0]-y[0]-dt)//36)%2)
    a=kernel((dt,)+tuple(u-v for u,v in zip(x[1:],y[1:])))
    return pha*np.kron(sum(g*t for g,t in zip(gs,a)),I3)
G=np.block([[block(x,y) for y in coords] for x in coords])
Y=np.vstack([block(x,point) for x in coords])
def ad(q):
    w,x,y,z=q;v=np.array([x,y,z])
    K=np.array([[0,-z,y],[z,0,-x],[-y,x,0]])
    return (2*w*w-1)*I3+2*np.outer(v,v)+2*w*K
def normrowcol(A):
    return max(np.linalg.norm(A,1),np.linalg.norm(A,np.inf))
def rowbound(x,ys):
    sr=0.
    for y in ys:
        dt=(x[0]-y[0]+18)%36-18
        cf=kernel((dt,)+tuple(u-v for u,v in zip(x[1:],y[1:])))
        sr+=sum(abs(v) for v in cf)
    return sr
print('structural inverse compression cap',max(rowbound(x,coords) for x in coords))
assert max(rowbound(x,coords) for x in coords)<.39
parts={}; qsp=(3/5,0,0,4/5)
def delta_block(A,j,q):
    axis,sg=((0,-1),(1,1),(1,1),(0,-1))[j]
    D0=ad(q)-I3
    l=24*j; r=l+12
    A[l:r,r:r+12]=-sg*np.kron((I4-gm[axis])/2,D0)
    A[r:r+12,l:r]=-sg*np.kron((I4+gm[axis])/2,D0.T)
delta=np.zeros((96,96),complex)
delta_block(delta,0,qsp);delta_block(delta,1,qsp);delta_block(delta,2,qsp)
coords_t={}
for t in (11,13):
    for x,cl in arms[t].items():
        mat=[]
        for typ in ('M','E'):
            A=sum((float(v)*gm[a]@gm[b] for (a,b),v in cl.items() if (a!=0)==(typ=='M')),np.zeros((4,4),complex))
            mat.append(np.kron(A,np.array([[0.,0.,1.]])))
        zz=(t,*x)
        coords_t[t,x]=mat,np.hstack([block(zz,y) for y in coords]),block(zz,point)
nn=len(coords_t)
assert all(sum(sum(abs(v) for v in cl.values()) for cl in arms[t].values())<=5 for t in (11,13))
print('source support points',nn)
gx_max=max(rowbound((t,*x),coords) for t,x in coords_t)
gy_max=sum(rowbound(x,[point]) for x in coords)
print('source side block bounds',gx_max,gy_max)
def ports(q):
    delta_block(delta,3,q)
    Z=np.eye(96,dtype=complex)+np.einsum('ij,jk->ik',G,delta)
    lu,piv=lu_factor(Z)
    U=np.triu(lu); L=np.tril(lu,-1)+np.eye(96)
    perm=np.arange(96)
    for i,j in enumerate(piv):perm[i],perm[j]=perm[j],perm[i]
    R=Z[perm,:]-np.einsum("ij,jk->ik",L,U)
    assert normrowcol(R)<1e-11 and normrowcol(L)*normrowcol(U)<1e2
    di=np.diag(U); assert min(abs(di))>.1
    pp=sqrt(np.prod(np.sqrt(di.real**2+di.imag**2)))
    inv=lu_solve((lu,piv),Y)
    RR=Y-np.einsum('ij,jk->ik',Z,inv)
    assert normrowcol(RR)<1e-11 and max(np.linalg.norm(inv,2),np.linalg.norm(Y,2))<.5
    upd=np.einsum("ij,jk->ik",delta,inv)
    mr=-np.kron(gm[0]@gm[1],np.array(qsp[1:]).reshape(3,1))/2
    out=np.zeros((2,2,2)) # arms, sign of M +/- E, spin H+ H-
    for (t,x),(mats,X,g) in coords_t.items():
        X0=np.einsum("ij,jk->ik",g-np.einsum("ij,jk->ik",X,upd),mr)
        for j,k in enumerate((1,-1)):
            M=mats[0]+k*mats[1]
            # Input probe is M+kE=kE, since M0 precisely zero.
            K=-k*np.einsum("ij,jk->ik",M,X0)
            ell1=np.trace(K);ell2=np.trace(gm[0]@K)
            assert abs(ell1.imag)+abs(ell2.imag)<1e-8
            out[int(t==13),j,0]+=(-ell2.real-ell1.real)/2
            out[int(t==13),j,1]+=(-ell2.real+ell1.real)/2
    assert np.max(abs(out))<.01
    return pp,out
# Gauss-Legendre z and Chebyshev second-kind q0. Wilson e^(48 q0) = exp(48)
# exp(48(q0-1)); uses harmless common positive scale.
zs,zws=np.polynomial.legendre.leggauss(7); zws/=2
def P7(x):return (429*x**7-693*x**5+315*x**3-35*x)/16
def D7(x):return (3003*x**6-3465*x**4+945*x**2-35)/16
for z,zw in zip(zs,zws):
    f=F.from_float(float(z)); e=F(5,10**15)
    assert P7(f-e)*P7(f+e)<0
    assert abs(D7(f))>2 and abs(f)<F(96,100)
    w=1/((1-f*f)*D7(f)**2)
    assert abs(w-F.from_float(float(zw)))<F(1,10**14)
assert F(96**385,factorial(385))/(1-F(96,386))<F(1,10**60)
def exppoly(x):
    v=u=1.
    for j in range(1,385):
        v*=x/j; u+=v
    return u
exscale=exppoly(96.)
K=207;U=np.zeros((2,2,2)); V=0.
for k in range(1,K+1):
    x=trig(F(k,K+1),0)
    ww=2*trig(F(k,K+1),1)**2/(K+1)
    ex=exppoly(48*(1+x))/exscale
    for z,zw in zip(zs,zws):
        a=sqrt(1-x*x)
        q=(x,a*sqrt(1-z*z),0,a*z)
        p,w=ports(q)
        fac=ww*zw*p*ex
        V+=fac; U+=fac*w
Q=U/V; C=(Q[:,0,:]-Q[:,1,:])/4
assert .00189404<V*(1-2e-6)<V*(1+2e-6)<.00189407
assert min(C[0])-1e-7>4.8e-6 and max(C[0])+1e-7<5.2e-6
assert all(C[1]==0)
print('mass, Z scaled, raw N, Q conditional, cross',mass,V,U,Q,C,flush=True)
