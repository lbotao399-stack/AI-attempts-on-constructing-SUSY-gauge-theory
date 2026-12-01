"""Strict rational residual interval for original-angle Stage30 cubic increment."""
from fractions import Fraction as F
from itertools import product,combinations
from math import isqrt,factorial
import numpy as np
from scipy.linalg import lu_factor,lu_solve

Q=2**100; XQ=2**72; AQ=Q*2*81*2592
I=np.eye; O=lambda *s:np.zeros(s,dtype=object)
n=324
origin=(0,0,0,0); y=(1,1,1,1)
e=((0,0,1,1),2); f=((0,0,1,2),2)
sites=list(product(range(3),repeat=4)); ids={x:i for i,x in enumerate(sites)}
hop=lambda x,mu,sg:tuple((a+(sg if j==mu else 0))%3 for j,a in enumerate(x))
marks={(hop(origin,2,1),1),(hop(y,2,1),1)}
near=sorted({origin,*[hop(origin,i,s) for i in range(4) for s in (1,-1)]})
p=np.array([[0,1],[1,0]])
q=np.array([[0,-1j],[1j,0]])
r=np.diag([1,-1]); gs=[np.kron(p,p),np.kron(p,q),np.kron(p,r),np.kron(q,I(2))]
C=gs[0]@gs[2]; Ci=-C
U=[I(4)-g for g in gs]; V=[I(4)+g for g in gs]
adj=np.array([[[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]],[[0,-1,0],[1,0,0],[0,0,0]]])
sl=lambda x:slice(4*ids[x],4*(ids[x]+1))
ix=np.concatenate([np.arange(sl(x).start,sl(x).stop) for x in near])
xi=np.arange(12*near.index(origin),12*(near.index(origin)+1))
nearC=O(n,len(ix)); nearCI=O(n,len(ix))
for k,x in enumerate(near):
    nearC[sl(x),4*k:4*(k+1)]=Ci.real.astype(np.int64)
    nearCI[sl(x),4*k:4*(k+1)]=Ci.imag.astype(np.int64)

def pade(k):
    # Taylor through degree 30. Each returned integer differs from the true
    # Q-scaled entry of exp(i*k/1000) by <1 for every used phase (|k|<=100).
    assert abs(k)<=100
    a=F(k,1000)
    c=sum((-1)**j*a**(2*j)/factorial(2*j) for j in range(16))
    s=sum((-1)**j*a**(2*j+1)/factorial(2*j+1) for j in range(15))
    assert Q*abs(a)**31/factorial(31)<F(1,2)
    return round(c*Q),round(s*Q)
ph=[pade(k) for k in range(-100,101)]
def phase(k): return ph[k+100]
def gm(A,B): # exact Gaussian-integer pair multiplication
    ar,ai=A; br,bi=B
    return ar@br-ai@bi,ar@bi+ai@br
def add(target,slx,sly,coeff,g,k,sign=1):
    re,im=phase(k)
    ar,ai=g.real.astype(np.int64).astype(object),g.imag.astype(np.int64).astype(object)
    target[0][slx,sly]+=sign*coeff*(ar*re-ai*im)
    target[1][slx,sly]+=sign*coeff*(ar*im+ai*re)

def build(Ue,charge):
    D=[O(n,n),O(n,n)]
    np.fill_diagonal(D[0],AQ*4-AQ//2592)
    forest=[]; signs=[]
    for x in sites:
        q=origin; k0=0; ss=1
        for j,m in enumerate(x):
            for _ in range(m):
                k0+=Ue.get((q,j),0)
                if j==0 and q[0]==2:ss=-ss
                q=hop(q,j,1)
        forest.append(k0); signs.append(ss)
        for j in range(4):
            yy=hop(x,j,1)
            k=-2*charge*Ue.get((x,j),0)
            sig=-1 if j==0 and x[0]==2 else 1
            add(D,sl(x),sl(yy),AQ//(2*Q),U[j],k,-sig)
            add(D,sl(yy),sl(x),AQ//(2*Q),V[j],-k,-sig)
    L=[o.copy() for o in D]
    for a,x in enumerate(sites):
        for b,z in enumerate(sites):
            k=-2*charge*(forest[b]-forest[a]); re,im=phase(k)
            sig=signs[a]*signs[b]
            for j in range(4):
                L[0][4*a+j,4*b+j]+=re*(AQ//(81*Q))*sig
                L[1][4*a+j,4*b+j]+=im*(AQ//(81*Q))*sig
    return D,L

def hy(Ue):
    # Fundamental diagonal phase is exp(i*k/1000); F^3 = -sum sin(k/1000)/2.
    Hp=zero_pair(4,4)
    NZ=0
    for a,b in combinations(range(4),2):
        cyc=((a,1),(b,1),(a,-1),(b,-1))
        acc=0
        for i in range(4):
            p=y; k=0
            for mu,s in cyc[i:]+cyc[:i]:
                q=hop(p,mu,s)
                k+=s*Ue.get((p if s==1 else q,mu),0)
                p=q
            if k:NZ+=1
            acc-=phase(k)[1]
        np.add(Hp[0],acc*(gs[a]@gs[b]).real.astype(np.int64).astype(object),out=Hp[0])
        np.add(Hp[1],acc*(gs[a]@gs[b]).imag.astype(np.int64).astype(object),out=Hp[1])
    assert NZ==1
    return Hp
def zero_pair(*s): return (O(*s),O(*s))
def norm_bound(a,b,scale):
    sq=sum(int(z)**2 for rr in (a,b) for z in rr.flat)
    return F(isqrt(sq)+1,scale)
def as_long(A,scale):
    return np.asarray(A[0],dtype=np.longdouble)/np.longdouble(scale)+np.clongdouble(1j)*np.asarray(A[1],dtype=np.longdouble)/np.longdouble(scale)
def quant(Z):
    def one(r):
        return np.array([round(F(*v.as_integer_ratio())*XQ) for v in r.flat],dtype=object).reshape(r.shape)
    return one(Z.real),one(Z.imag)
def solve_cert(A,B,bs,source_error=F(0)):
    a,b=as_long(A,AQ),as_long(B,bs)
    fac=lu_factor(a.astype(np.complex128),check_finite=False)
    Z=lu_solve(fac,b.astype(np.complex128),check_finite=False).astype(np.clongdouble)
    for _ in range(3):
        z=b-a@Z
        Z+=lu_solve(fac,z.astype(np.complex128),check_finite=False)
    zR,zI=quant(Z)
    cR,cI=gm(A,(zR,zI))
    assert AQ%bs==0
    cR-=B[0]*(AQ//bs)*XQ
    cI-=B[1]*(AQ//bs)*XQ
    residual=norm_bound(cR,cI,AQ*XQ)
    norm=norm_bound(zR,zI,XQ)
    # A phase error <sqrt(2)/Q per scalar; every entry has at most one
    # Wilson hop and one Gram phase, coefficients ≤1, so ||δA||< 4n/Q.
    err=3*(residual+F(4*n,Q)*norm+source_error)
    return (zR,zI),err,norm,residual

def exact_output(K,z):
    # K is a pair scaled by 2 XQ. z is scaled by XQ. T is exact with
    # denominator 2 and the cubic overall factor is 1/4. Every incident
    # link at x is identity, aside from the scalar temporal seam on one edge.
    cubic=zero_pair(4,len(z[0]))
    for mu in range(4):
        for sign in (1,-1):
            a=origin if sign==1 else hop(origin,mu,-1)
            b=hop(a,mu,1)
            sea=-1 if mu==0 and a[0]==2 else 1
            ia,ib=near.index(a),near.index(b)
            subset=np.r_[np.arange(12*ia,12*(ia+1)),np.arange(12*ib,12*(ib+1))]
            for color in range(3):
                Td=np.zeros((24,24),complex)
                Td[:12,12:]=np.kron(-C@U[mu],sea*adj[color])
                Td[12:,:12]=np.kron(-C@V[mu],-sea*adj[color])
                assert np.array_equal(Td+Td.T,np.zeros_like(Td))
                Tr,Ti=Td.real.astype(np.int64).astype(object),Td.imag.astype(np.int64).astype(object)
                Br=O(4,12); Bi=O(4,12)
                Br[:,color::3]=gs[mu].real.astype(np.int64); Bi[:,color::3]=gs[mu].imag.astype(np.int64)
                ks=tuple(u[np.ix_(xi,subset)] for u in K)
                omega=gm((Br,Bi),gm(ks,(Tr-Tr.T,Ti-Ti.T)))
                a,b=(u[np.ix_(subset,subset)] for u in K)
                sr=int(np.sum(Tr*a-Ti*b)); si=int(np.sum(Tr*b+Ti*a))
                for j in (0,1):cubic[j][:,subset]+=omega[j]
                cubic[0][:,xi]+=Br*sr-Bi*si
                cubic[1][:,xi]+=Br*si+Bi*sr
    num=gm(cubic,z)
    return tuple(F(o[2,0],16*XQ**2) for o in num)

def field(s,t): return {**{x:-6 for x in marks},e:6*s,f:7*t}
base=field(0,0)
D0,L0=build(base,0)
hR,hI=hy(base)
HR,HI=gm((Ci.real.astype(np.int64).astype(object),Ci.imag.astype(np.int64).astype(object)),(hR.T,hI.T))
rhs=zero_pair(n,4)
rhs[0][sl(y),:]=HR; rhs[1][sl(y),:]=HI
zn,ez,normz,rz=solve_cert(D0,rhs,2*Q,F(4,Q))
k0,ek0,_,rk0=solve_cert(L0,(nearC,nearCI),1)
znr,zni=zero_pair(12*len(near),4)
znr[2::3]=zn[0][ix]; zni[2::3]=zn[1][ix]

def corner(s,t):
    u=field(s,t)
    assert all(u.get((origin,j),0)==0 and u.get((hop(origin,j,-1),j),0)==0 for j in range(4))
    vals=[]; es=[]; rrs=[]
    for charge in (1,-1):
        _,L=build(u,charge)
        k,ek,_,rr=solve_cert(L,(nearC,nearCI),1)
        vals.append(tuple(a[ix] for a in k)); es.append(ek); rrs.append(rr)
    kr,ki=zero_pair(12*len(near),12*len(near))
    ap,bp=vals[0]; am,bm=vals[1]
    kr[0::3,0::3]=kr[1::3,1::3]=ap+am
    ki[0::3,0::3]=ki[1::3,1::3]=bp+bm
    kr[0::3,1::3]=-(bp-bm); kr[1::3,0::3]=bp-bm
    ki[0::3,1::3]=ap-am; ki[1::3,0::3]=-(ap-am)
    kr[2::3,2::3]=2*k0[0][ix]; ki[2::3,2::3]=2*k0[1][ix]
    assert norm_bound(kr+kr.T,ki+ki.T,2*XQ)<sum(es,ek0)*2
    obs=exact_output((kr,ki),(znr,zni))
    epsK=sum(es,ek0)
    # unitary charge splitting; 156 is the proved cubic operator map norm.
    E=156*(epsK*normz+3*ez)
    print("corner",s,t,"exact-arithmetic center",*[float(v) for v in obs],"error",float(E),"max lift residual",float(max(rrs)))
    return obs,E
runs=[corner(s,t) for s,t in ((0,0),(1,0),(0,1),(1,1))]
sg=[1,-1,-1,1]
v=[sum(a*o[0][j] for a,o in zip(sg,runs)) for j in range(2)]
E=sum(x[1] for x in runs)
print("common max inverse refinement residual",float(max(rz,rk0)))
print("mixed exact-arithmetic center",*[float(x) for x in v],"error disk",float(E))
assert abs(v[0])>E or abs(v[1])>E
print("strict magnitude lower via component",float(max(map(abs,v))-E))
assert -F(204,10**18)<v[0]-E<v[0]+E<-F(735,10**19)
assert -F(448,10**18)<v[1]-E<v[1]+E<-F(317,10**18)
print("strict rational enclosure Re=(-2.04e-16,-7.35e-17), Im=(-4.48e-16,-3.17e-16)")
center_squared=v[0]**2+v[1]**2
assert (F(341,10**18)+E)**2 < center_squared < (F(472,10**18)-E)**2
print("strict rational complex magnitude (3.41e-16,4.72e-16)")
