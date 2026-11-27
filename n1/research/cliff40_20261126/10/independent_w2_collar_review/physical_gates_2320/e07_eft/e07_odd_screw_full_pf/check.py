from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
import hashlib,sys,json,numpy as np
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
for fn,sha in [('ward_sample.py','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'),('wilson_gauge.py','fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')]:
    assert hashlib.sha256((p/fn).read_bytes()).hexdigest()==sha
sys.path.insert(0,str(p))
from ward_sample import GAMMA,PROJECTORS,shifts
from wilson_gauge import geometry,curvature
N=2; V=N**4; x,fw,bw=geometry(N)
lookup={tuple(t):i for i,t in enumerate(x.tolist())}
def geo(d):
    f=fw.copy();b=bw.copy()
    for i,(t,r,s,v) in enumerate(x.tolist()):
        if t==N-1:f[i,0]=lookup[(0,(r+d)%N,s,v)]
        if t==0:b[i,0]=lookup[(N-1,(r-d)%N,s,v)]
    assert all(np.array_equal(b[f[:,j],j],np.arange(V)) for j in range(4))
    assert all(np.array_equal(f[f[:,i],j],f[f[:,j],i]) for i,j in combinations(range(4),2))
    return x,f,b
C=np.kron(GAMMA[0]@GAMMA[2],np.eye(3))
Cb=np.kron(np.eye(V),C)
raw=np.zeros((V,4,4),dtype=np.int64);raw[:,:,0]=5
raw[0,1]=[3,4,0,0];raw[0,2]=[3,0,4,0];raw[lookup[(N-1,0,0,0)],0]=[3,0,0,4]
U=raw/5
def rawmul(q,r):
    a,b,c,d=q;e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g+c*e+d*f-b*h,a*h+d*e+b*g-c*f)
def inverse(q):return q[0],-q[1],-q[2],-q[3]
def first(U,g,z,i,j):
    f=g[1];a=int(f[z,i]);b=int(f[z,j])
    q=(1,0,0,0)
    for u in (U[z,i],U[a,j],inverse(U[b,i]),inverse(U[z,j])):q=rawmul(q,list(map(int,u)))
    return q
def action(g):return sum(1-F(first(raw,g,z,i,j)[0],625) for z in range(V) for i,j in combinations(range(4),2))
P12=first(raw,geo(0),0,1,2)[1:];P13=first(raw,geo(0),0,1,3)[1:]
assert any(int(v) for v in np.cross(P12,P13))
def make(g,ap):
    w,r=shifts(U,g)
    if not ap:
        r=r.copy()
        r[0,x[:,0]==N-1]*=-1;r[1,x[:,0]==0]*=-1
    D=4*np.eye(12*V,dtype=complex)
    for e in range(8):
        for s in range(V):
            y=int(w[e,s]);D[12*s:12*s+12,12*y:12*y+12]-=np.kron(PROJECTORS[e],r[e,s])
    A=np.einsum('ik,kj->ij',Cb,D,optimize=False)
    assert np.max(abs(A+A.T))<1e-14
    return D,A
def pf_float(A):
    A=A.copy();ph=1;ln=0.
    for i in range(0,len(A)-1,2):
        j=i+1+int(np.argmax(abs(A[i,i+1:])))
        if j!=i+1:A[[i+1,j]]=A[[j,i+1]];A[:,[i+1,j]]=A[:,[j,i+1]];ph*=-1
        v=A[i,i+1];assert abs(v)>1e-12
        ph*=v/abs(v);ln+=np.log(abs(v))
        if i+2<len(A):
            u=A[i,i+2:].copy();w=A[i+1,i+2:].copy()
            # Reference only; full N6 use streamed triangular tiles (see note).
            A[i+2:,i+2:]-=(np.outer(u,w)-np.outer(w,u))/v
    assert abs(ph.imag)<1e-10
    return int(np.sign(ph.real)),float(ln)
def residue(A,p):
    sm=next(j for j in range(p) if j*j%p==p-1)
    R=np.rint(A.real*50);I=np.rint(A.imag*50)
    assert np.max(abs(A-(R+1j*I)/50))<2e-15
    return (R.astype(np.int64)+sm*I.astype(np.int64))*pow(50,-1,p)%p
def pf_mod(A,p):
    A=A.copy();out=1
    for i in range(0,len(A)-1,2):
        ks=np.flatnonzero(A[i,i+1:])
        if len(ks)==0:return 0
        j=i+1+int(ks[0])
        if j!=i+1:A[[i+1,j]]=A[[j,i+1]];A[:,[i+1,j]]=A[:,[j,i+1]];out=-out
        v=int(A[i,i+1]);out=out*v%p
        x=A[i,i+2:].copy();y=A[i+1,i+2:].copy()
        A[i+2:,i+2:]=(A[i+2:,i+2:]-(np.outer(x,y)-np.outer(y,x))%p*pow(v,-1,p))%p
    return int(out%p)
def det_mod(A,p):
    A=A.copy();out=1
    for i in range(len(A)):
        ks=np.flatnonzero(A[i:,i])
        if len(ks)==0:return 0
        j=i+int(ks[0])
        if j!=i:A[[i,j]]=A[[j,i]];out=-out
        z=int(A[i,i]);out=out*z%p
        A[i+1:,i+1:]=(A[i+1:,i+1:]-np.outer(A[i+1:,i]*pow(z,-1,p)%p,A[i,i+1:]))%p
    return out
def mm(a,b,p):return (a@b)%p
op=np.flatnonzero(np.repeat(x.sum(axis=1)%2,12));ep=np.flatnonzero(np.repeat(1-x.sum(axis=1)%2,12))
rows=[]
for d in (0,1):
    g=geo(d)
    S=action(g)
    assert abs(float(S)-curvature(U,g)[1])<1e-12
    for ap in (True,False):
        D,A=make(g,ap);pf,log=pf_float(A)
        assert pf==1 # independent m=0 nonparallel W argument
        mods={}
        for prime in (65537,65521):
            dm,am=residue(D,prime),residue(A,prime)
            cm=residue(-Cb[np.ix_(op,op)],prime)
            N0=(dm[np.ix_(op,op)]-4*np.eye(len(op),dtype=np.int64))%prime
            assert not np.any(mm(N0,N0,prime))
            ful=pf_mod(am,prime)
            assert ful and ful**2%prime==det_mod(am,prime)
            OOinv=mm((pow(4,-1,prime)*np.eye(len(op),dtype=np.int64)-pow(16,-1,prime)*N0)%prime,cm,prime)
            ao=am[np.ix_(op,op)];assert np.array_equal(mm(OOinv,ao,prime),np.eye(len(op),dtype=np.int64))
            b=am[np.ix_(ep,op)]
            eff=(am[np.ix_(ep,ep)]+mm(mm(b,OOinv,prime),b.T,prime))%prime
            assert not np.any((eff+eff.T)%prime)
            patt=(-1)**(len(op)//12)*pow(4,len(op)//2,prime)%prime
            assert patt==pf_mod(ao,prime)
            assert ful==(patt*pf_mod(eff,prime))%prime
            mods[str(prime)]=ful
        rows.append(dict(shift=[d,0,0],AP=ap,action_exact=str(S),Pf_sign=pf,log_abs_pf_engineering=log,full_reduced_modular_Pf=mods))
assert action(geo(1))!=action(geo(0))
print(json.dumps(dict(status='PASS',N=N,full_skew_dimension=12*V,reduced_skew_dimension=6*V,
    odd_reject_original_form=True,physical_N6_factor_not_run=True,checks=rows),indent=2))
