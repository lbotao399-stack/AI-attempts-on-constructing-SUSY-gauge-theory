from fractions import Fraction as F
from pathlib import Path
import hashlib
p=Path(__file__).resolve().parent
source=(p/'native_six_rhs.py').read_bytes()
sx=source.decode().split('for k in (0,1,2,3):')[0]
sx=sx.replace('raw[0,xs[:,0]==1]=np.diag([1,-1,-1])','\n if k==0:raw[0,xs[:,0]==1]=np.diag([1,-1,-1])').replace('if k==0 else','if k<=0 else').replace('if k: assert','if k>0: assert')
exec(compile(sx,'<original-native-six-rhs>','exec'))
def Ipair(v,qd=1):
    return (np.rint(v.real*qd).astype(np.int64),np.rint(v.imag*qd).astype(np.int64))
def ge(am,x):
    ar,ai=am; xr,xi=x
    def run(a,b):return np.einsum('ij,xjcr->xicr',a,b,optimize=False)
    return run(ar,xr)-run(ai,xi),run(ar,xi)+run(ai,xr)
def integer_resid(Z,k):
    dd=2**39
    x=Ipair(Z,dd)
    U=np.repeat(ap[:,:,None],3,axis=2).astype(np.int64)
    if k==0:U[0,xs[:,0]==1,1:]*=-1
    a=np.ones((16,81),dtype=np.int64)
    for ci,c in enumerate(cp):
      for xi,o in enumerate(offs):
        if c[0]==0 and o[0]==-1:a[ci,xi]=-1
    W=[10367*z for z in x]
    for d in range(4):
      for pp, ddex, u in [(minus[d],dest[d],U[d]),(plus[d],prev[d],U[d,prev[d]])]:
        val=ge(Ipair(pp,2),tuple(z[ddex]*u[:,None,:,None] for z in x))
        for ri,v in enumerate(val):W[ri]-=1296*v
    for i,z in enumerate(x):
      sums=np.sum(a[:,:,None,None,None]*z[ids],axis=1)
      base=np.empty_like(z)
      base[ids]=a[:,:,None,None,None]*sums[:,None,:,:,:]
      W[i]+=32*base
    Y0=np.zeros_like(x[0]); YY=np.zeros((16,4,3,6),dtype=np.int64); YY[0,1,:,:3]=np.eye(3,dtype=np.int64);YY[0,2,:,3:]=np.eye(3,dtype=np.int64)
    Y0[ids]=a[:,:,None,None,None]*YY[:,None,:,:,:]
    W[0]-=288*dd*Y0
    mm=[]
    for j in range(6):mm.append(sum(int(v)*int(v) for w in W for v in w[:,:,:,j].flat))
    # Residual norm <=1e-8 per true exact complex RHS, independent of floating solve.
    print("resid",k,(max(mm)**.5)/(2592*dd))
    assert max(mm)*10**16 <= (2592*dd)**2
    # Coarse S on six stated diagonal entries, exact dyadic Q denominator 9.
    Sm=YY[0]*9*dd-(a[0,:,None,None,None]*x[0][ids[0]]).sum(axis=0)
    tra=F(sum(int(Sm[1,i,i]+Sm[2,i,i+3]) for i in range(3)),18*dd)
    delta=F(3,10**8)/F(4726,10000)
    return tra-delta,tra+delta
zz=[]
for k in (-1,0):
    Q,Qt,L,Ld=model(k)
    Y=np.zeros((16,4,3,6),dtype=complex);Y[0,1,:,:3]=np.eye(3);Y[0,2,:,3:]=np.eye(3)
    rhs=Qt(Y);Z=Cheby(L,Ld,rhs,224)
    assert np.isfinite(Z).all()
    zz.append(integer_resid(Z,k))
print('exact-residual trace scalar flat/twisted',[(float(x),float(y)) for x,y in zz])
assert zz[1][0]-zz[0][1]>F(159,10000)
from itertools import combinations
I0=np.eye(4,dtype=complex)
for n in range(5):
  for run in combinations(range(4),n):
    W=I0
    for j in run:W=W@gam[j]
    if n==0:assert np.all(W.diagonal().real==1)
    elif n==4:assert np.array_equal(W.diagonal().real,[-1,-1,1,1])
    else:assert not W.diagonal().real.any()
print('PASS native Clifford diagonal and strict scalar trace drift > .0159')

