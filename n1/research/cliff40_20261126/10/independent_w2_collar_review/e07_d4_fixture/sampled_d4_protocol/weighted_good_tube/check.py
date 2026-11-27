import argparse,hashlib,io,json,math,sys,time,types
from pathlib import Path
import numpy as np
a=argparse.ArgumentParser()
for k in ('field','anchors','native-dir','midpoint'):
    a.add_argument('--'+k,type=Path,required=True)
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
with np.load(io.BytesIO(read('anchors',a.anchors)),allow_pickle=False) as f:X=f['center']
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
# Input and normalized clover intervals supplied by preceding pinned source.
from fractions import Fraction as Q
def row_square(I0):
    return sumdir(up(np.maximum(np.abs(I0[0]),np.abs(I0[1]))**2).ravel())
def sumdir(x):
    z=0.
    # Pairwise outward sum; bound each elementary node.
    x=np.ravel(x)
    while x.size>1:
        n=(len(x)//2)*2
        y=up(x[:n:2]+x[1:n:2])
        x=np.concatenate((y,x[n:]))
    return float(x[0]) if x.size else z
def sqsum(I):
    return sumdir(np.array([row_square(z) for z in I]))
def rownorm(I):
    return float(up(2*up(np.sqrt(sqsum(I)))))
bidx=np.flatnonzero(ts==3)
O=rownorm([idx(v,0) for f in fc[3:] for v in f])
BB=rownorm([idx(v,bidx) for f in fc[3:] for v in f])
J=[]
for t0 in (2,3):
    i=np.flatnonzero(ts==t0); j=g[1][i,0]
    d=[]
    for F in fc:
        for k in range(3):
            rf=sm(mul((R[0,i,0,k,l],R[1,i,0,k,l]),idx(F[l],j)) for l in range(3))
            d.append(add(rf,neg(idx(F[k],i))))
    J.append(rownorm(d))
Xn=float(up(np.sqrt(sqsum([pt(X.real),pt(X.imag)]))))
# Freeze exact rational upper caps at 1e-6 granularity.
cap=lambda x: Q(int(np.ceil(up(x*1e6))),10**6)+Q(1,10**6)
O0,B0,J2,J3,Xbin=map(cap,[O,BB,*J,Xn])
g0=Q(5,7776); r=Q(2999,10**15); X0=Xbin+r/g0
WB0=O0*B0; WD0=Q(3,4)*O0*(J2+J3)  # norm sqrt(2) of time difference ≤1.5
bb_lower=Q('0.0143625740005238')-r*WB0/g0
d4_lower=Q('0.0039745068040867')-r*WD0/g0
assert min(bb_lower,d4_lower)>0
def test(d):
    if 16*d>=g0:return None
    dx=16*d*X0/(g0-16*d)
    ds=28*d; db=408*d; dj=1440*d # integer upper caps for 16sqrt3,16sqrt648,40sqrt1296
    WBB=(O0+ds)*(B0+db)
    DD=((J2+dj)+(J3+dj))
    WDD=Q(3,4)*(O0+ds)*DD
    diffB=ds*(B0+db)+O0*db
    diffD=(Q(3,4)*(2*dj*(O0+ds)+(J2+J3)*ds))+d*(J2+J3)*O0
    return bb_lower-WBB*dx-diffB*X0,d4_lower-WDD*dx-diffD*X0
k=next(k for k in range(1,53) if (m:=test(Q(1,2**k))) is not None and min(m)>0)
dt=Q(1,2**k); p=4*6**4
assert min(m)>0 and k<52 and (z:=test(2*dt)) is not None and min(z)<=0
log_haar_upper=p*np.log10(3*float(dt)**3)
# β=8, action <=12V; an upper bound for gauge-only probability, not Pf-weighted probability.
log_gauge_upper=log_haar_upper+8*12*6**4/np.log(10.)
mid=a.midpoint.read_bytes()
assert hashlib.sha256(mid).hexdigest()=='d741ecd79df006a1d94ec5372e6743266ba1c2638334582f0ee969fe018626bc'
print(json.dumps(dict(status='PASS',scope='same measured N6 and exact normalized local product perturbations only; no solve',
  field_specific_directed_upper={'B_source':float(O0),'B_sink_t3':float(B0),'DeltaF_t2':float(J2),'DeltaF_t3':float(J3),'X_cache_fro':float(Xbin)},
  weighted_actual_row_bounds={'BB':float(WB0),'D4_B':float(WD0)},local_product_radius=str(dt),
  same_field_tube_floors_BBneg_D4=list(map(float,m)),next_dyadic_radius_formula_fails=list(map(float,z)),
  rho_improvement=2**(52-k),exact_gauge_only_upper_power_of_two=-(3*k-2)*p+2*8*12*6**4,haar_log10_upper_approx=float(log_haar_upper),gauge_only_log10_upper_approx=float(log_gauge_upper),
  weighted_ensemble_good_mass='not bounded: Wilson-gauge-only bound is not Pf/envelope reweighting'),indent=2))

