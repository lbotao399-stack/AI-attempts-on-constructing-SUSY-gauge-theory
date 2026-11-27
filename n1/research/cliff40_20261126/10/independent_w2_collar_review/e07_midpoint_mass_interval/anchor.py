from fractions import Fraction as F
import argparse,hashlib,io,json,math,sys,time,types
from pathlib import Path
import numpy as np
a=argparse.ArgumentParser()
for k in ('field','anchors','native-dir','midpoint'):
    a.add_argument('--'+k,type=Path,required=True)
a.add_argument('--anchor',choices=('minus','center','plus'),required=True)
a=a.parse_args()
pins={'field':'86409fbaf506a5d7e13a878cee713bf7631785331bec6e5dbdcef8f27c713049',
      'anchors':'7953ccdccd497f6a646e2db392fb6ec228658fe3aee83b815aa0b1506b1263d9',
      'hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013',
      'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e',
      'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'}
def read(k,p):
    b=p.read_bytes()
    if hashlib.sha256(b).hexdigest()!=pins[k]:raise ValueError('hash '+k)
    return b
for k in ('hermitian.py','wilson_gauge.py','ward_sample.py'):
    b=read(k,a.native_dir/k);n=k[:-3];m=types.ModuleType(n);sys.modules[n]=m;exec(compile(b,k,'exec'),m.__dict__)
import ward_sample as w; from wilson_gauge import geometry
U=np.load(io.BytesIO(read('field',a.field)),allow_pickle=False)
with np.load(io.BytesIO(read('anchors',a.anchors)),allow_pickle=False) as f:X=f[a.anchor]
assert X.shape==(1296,4,3,12) and X.dtype==np.complex128 and np.isfinite(X).all()
down=lambda x:np.nextafter(x,-np.inf);up=lambda x:np.nextafter(x,np.inf)
pt=lambda x:(x,x)
def add(A,B):return down(A[0]+B[0]),up(A[1]+B[1])
def neg(A):return -A[1],-A[0]
def mul(A,B):
    v=(A[0]*B[0],A[0]*B[1],A[1]*B[0],A[1]*B[1])
    return down(np.minimum.reduce(v)),up(np.maximum.reduce(v))
def positive_reciprocal(x):
    if np.min(x[0])<=0:raise ValueError('norm lower nonpositive')
    return down(1/x[1]),up(1/x[0])
N=None
for k in range(4):
    vv=mul(pt(U[:,:,k]),pt(U[:,:,k]))
    N=vv if N is None else add(N,vv)
iv=positive_reciprocal(N)
# Adjoint rotation of EXACT normalized dyadic quaternion, evaluated without sqrt.
R=np.empty((2,1296,4,3,3))
for i in range(3):
    for j in range(3):
        v=mul(pt(U[:,:,i+1]),pt(U[:,:,j+1]))
        if i==j:
            v=add(v,mul(pt(U[:,:,0]),pt(U[:,:,0])))
        else:
            k=3-i-j; s=1 if (i-j)%3==1 else -1
            v=add(v,mul(pt(s*U[:,:,0]),pt(U[:,:,k+1])))
        v=mul(mul(v,pt(2.)),iv)
        if i==j:v=add(v,pt(-1.))
        R[...,i,j]=v
q=4+dict(minus=-1/2592,center=-1/5184,plus=0.)[a.anchor]; qi=(down(q),up(q))
mass_exact=dict(minus=F(-1,2592),center=F(-1,5184),plus=F(0))[a.anchor]
assert F(float(qi[0]))<=4+mass_exact<=F(float(qi[1]))
re=mul(qi,pt(X.real)); im=mul(qi,pt(X.imag))
g=geometry(6); t=g[0][:,0]
def sl(A,i):return A[0][:,i],A[1][:,i]
def put(A,i,p):
    A[0][:,i]=p[0];A[1][:,i]=p[1]
for mu in range(4):
    for d in (0,1):
        k=2*mu+d; dst=g[1+d][:,mu]
        rr=R[:,:,mu] if d==0 else R[:,dst,mu].transpose(0,1,3,2)
        if mu==0:
            wrap=t==(5 if d==0 else 0)
            rr=rr.copy();rr[:,wrap]=-rr[::-1,wrap]
        for i,j in zip(*np.nonzero(w.PROJECTORS[k])):
            c=-w.PROJECTORS[k,i,j]
            assert c.real==0 or c.imag==0
            for out_color in range(3):
                out=(i,out_color)
                for l in range(3):
                    coef=(rr[0,:,out_color,l,None],rr[1,:,out_color,l,None])
                    E,D=pt(X.real[dst,j,l]),pt(X.imag[dst,j,l])
                    if c.imag:E,D=neg(D),E;sign=c.imag
                    else:sign=c.real
                    coef=mul(coef,pt(sign))
                    idx=(slice(None),i,out_color)
                    for A,src in ((re,E),(im,D)):
                        nv=add((A[0][idx],A[1][idx]),mul(coef,src))
                        A[0][idx],A[1][idx]=nv
E=np.eye(12).reshape(4,3,12)
re[0][0]=down(re[0][0]-E);re[1][0]=up(re[1][0]-E)
m=max(float(np.max(abs(x))) for x in (*re,*im))
rp=float(up(np.sqrt(up(float(2*X.size)*up(m*m)))))
assert rp<1e-9

# Continue after normalized quaternion rotation intervals from provenance preamble.
g=geometry(6); ts=g[0][:,0]
sqrtI=lambda v:(down(np.sqrt(v[0])),up(np.sqrt(v[1])))
I=positive_reciprocal(sqrtI(N))
A=[mul(pt(U[...,k]),I) for k in range(4)]
def sm(xx):
    s=None
    for x in xx:s=x if s is None else add(s,x)
    return s
def qmul(x,y):
    return [sm([mul(x[0],y[0]),*(neg(mul(x[i],y[i])) for i in (1,2,3))])]+[
      sm([mul(x[0],y[i]),mul(y[0],x[i]),mul(x[j],y[k]),neg(mul(x[k],y[j]))])
       for i,j,k in ((1,2,3),(2,3,1),(3,1,2))]
idx=lambda I,key:(I[0][key],I[1][key])
def leaf(steps):
    site=np.arange(1296); v=[pt(np.ones(1296))]+[pt(np.zeros(1296))]*3
    for ax,sgn in steps:
        if sgn==-1:site=g[2][site,ax]
        u=[idx(co,(site,ax)) for co in A]
        if sgn==-1:u=[u[0]]+[neg(z) for z in u[1:]]
        v=qmul(v,u)
        if sgn==1:site=g[1][site,ax]
    return v
fc=[]
for mu,nu in w.PLANES:
    steps=[(mu,1),(nu,1),(mu,-1),(nu,-1)]
    ps=[leaf(steps[i:]+steps[:i]) for i in range(4)]
    fc.append([mul(sm(p[k] for p in ps),pt(.5)) for k in (1,2,3)])
s0=pt(np.array(0.))
def cu(a,c):
    assert float(c.real).is_integer() and float(c.imag).is_integer()
    return mul(a,pt(c.real)),mul(a,pt(c.imag))
def cm(A,B):
    return add(mul(A[0],B[0]),neg(mul(A[1],B[1]))),add(mul(A[0],B[1]),mul(A[1],B[0]))
def ca(A,B):return add(A[0],B[0]),add(A[1],B[1])
def row(f,picks,mat):
    # Each spin element is independent exact Gaussian integer; no rounded complex dot.
    out={}
    for a in range(4):
        for b in range(4):
            nz=[k for k in picks if mat[k,a,b]!=0]
            if not nz:continue
            for i in range(3):
                terms=[cu(f[k][i],mat[k,a,b]) for k in nz]
                out[a,i,b]=tuple(sm(v[z] for v in terms) for z in (0,1))
    return out
O=row([[idx(v,0) for v in f] for f in fc],range(3,6),w.BIVECTOR)
def contract(F,picks,M,prop):
    L=row(F,picks,M)
    sm0=None
    for (a,i,b),c in L.items():
        for j in range(3):
            for d in range(4):
                v=O.get((d,j,a))
                if v is None:continue
                z=cm(cm(c,prop(b,i,d,j)),v)[0]
                if w.GAMMA[0,a,a].real==1:z=neg(z)
                sm0=z if sm0 is None else add(sm0,z)
    return sm(idx(sm0,k) for k in range(216))
def ontime(k):
    ii=np.flatnonzero(ts==k)
    one=[ [idx(v,ii) for v in f] for f in fc]
    return ii,one
ii,ff=ontime(3)
PP=X.reshape(1296,4,3,4,3)
BB=contract(ff,range(3,6),w.BIVECTOR,lambda b,i,d,j:(pt(PP[ii,b,i,d,j].real),pt(PP[ii,b,i,d,j].imag)))
def J(t):
    assert t in (2,3)
    i,f=ontime(t); j=g[1][i,0]
    zrot=(R[0,i,0],R[1,i,0])
    diff=lambda a,b:add(a,neg(b))
    transport=lambda source,k:sm(mul(idx(zrot,(slice(None),k,l)),source(l)) for l in range(3))
    dF=[[diff(transport(lambda l:idx(ff[l],j),k),v) for k,v in enumerate(u)]
        for ff,u in zip(fc,f)]
    def DP(b,k,d,l):
        A=PP[i,b,k,d,l]
        return (diff(transport(lambda c:pt(PP[j,b,c,d,l].real),k),pt(A.real)),
                diff(transport(lambda c:pt(PP[j,b,c,d,l].imag),k),pt(A.imag)))
    return contract(dF,range(6),w.BIVECTOR@w.GAMMA[0],DP)
D4=mul(add(J(2),neg(J(3))),pt(.5))
assert BB[1]<0<D4[0]
box=lambda x:[float(v).hex() for v in x]
print(json.dumps(dict(anchor=a.anchor,BBox=box(BB),D4Box=box(D4),r_upper_hex=float(rp).hex()),indent=2))

