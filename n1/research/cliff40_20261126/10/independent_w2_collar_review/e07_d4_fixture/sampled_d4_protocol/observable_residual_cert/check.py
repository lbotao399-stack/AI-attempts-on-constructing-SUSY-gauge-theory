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
q=4-1/5184; qi=(down(q),up(q))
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
r=float(up(np.sqrt(up(float(2*X.size)*up(m*m)))))
assert r<1e-9
# Exact analytic upper bounds on Frobenius w under normalized links.
# Midpoint BB w <=144sqrt(216)<2160. D4 w <=1152sqrt(216)<17280.
g_lower=5/7776
err={k:float(up(up(r*b)/down(g_lower))) for k,b in [('midpoint_BB',2160),('midpoint_D4_source_B',17280)]}
# Receipt marks are only engineering centers, not audited exact roundoff/calibration.
mid=a.midpoint.read_bytes()
assert hashlib.sha256(mid).hexdigest()=='d741ecd79df006a1d94ec5372e6743266ba1c2638334582f0ee969fe018626bc'
print(json.dumps(dict(status='PASS',scope='outward binary64 AP residual for exact normalized dyadic field; no solve; observed center evaluation separate',
  outward_max_component=m,outward_residual_Frobenius=r,lower_gap_exact='5/7776',dual_candidate='Y=0',
  rigorous_dual_norm_bounds={'BB':2160,'D4_against_B':17280},engineering_error_from_exact_functional_of_frozen_X=err,
  observed_midpoint_floating_record_sha256=hashlib.sha256(mid).hexdigest()),indent=2))

