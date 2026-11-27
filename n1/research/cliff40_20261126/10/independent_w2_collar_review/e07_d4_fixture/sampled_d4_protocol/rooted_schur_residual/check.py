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
# Verified normalized operator AP residual is in arrays re/im at this point.
def sum_upper(arr):
    a=np.ravel(arr)
    while a.size>1:
        n=a.size//2*2
        a=np.concatenate((up(a[:n:2]+a[1:n:2]),a[n:]))
    return a[0] if a.size else 0.
def bound(A,B):
    maxR=np.maximum(abs(A[0]),abs(A[1])); maxI=np.maximum(abs(B[0]),abs(B[1]))
    return float(up(np.sqrt(up(sum_upper(up(maxR*maxR))+sum_upper(up(maxI*maxI))))))
assert np.array_equal(np.diag(w.GAMMA[0]),[1,1,-1,-1])
Y=X # raw Frobenius test, no coherent adjoint claim
# Largest native weak field stability is irrelevant for singleton exterior; exact gamma=1+m.
gam=down(1-1/5184)
I=(0,2,3,4); params=[]
for l,s,r in ((0,1,2),(4,5,0)):
    e=(t==s)
    rr=bound(tuple(a[e] for a in re),tuple(a[e] for a in im))
    # Outgoing map is P_plus on left and P_minus on right; sign AP affects phases only, not norms.
    face=slice(2,4); v=np.concatenate((Y[t==l,face],Y[t==r,:2]))
    h=bound(pt(v.real),pt(v.imag))
    generic=up(up(2*rr)/down(np.sqrt(gam)))
    split=up(up(2*up(np.sqrt(2.)))*rr)
    params.append(dict(slab_site=s,left=l,right=r,native_residual_Fro_upper=rr,output_dual_port_Fro_upper=h,
          face_split_upper=float(split),generic_face_error_upper=float(generic)))
agg=lambda k:float(sum_upper(np.asarray([up(p[k]*p['output_dual_port_Fro_upper']) for p in params])))
glob=float(up(up(2*bound(pt(Y[np.isin(t,I)].real),pt(Y[np.isin(t,I)].imag)))*up(np.sqrt(sum_upper(np.array([up(up(p['native_residual_Fro_upper']**2)/gam) for p in params]))))))
assert agg('generic_face_error_upper')<=glob and 0<agg('generic_face_error_upper')<1e-11
mid=a.midpoint.read_bytes()
assert hashlib.sha256(mid).hexdigest()=='d741ecd79df006a1d94ec5372e6743266ba1c2638334582f0ee969fe018626bc'
print(json.dumps(dict(status='PASS',scope='raw Frobenius bilinear test x=y=archived X on retained slices; original AP and exact normalized dyadic U; no solve',
  retained=list(I),gamma_exact='5183/5184',slabs=params,
  support_local_sum_generic_upper=agg('generic_face_error_upper'),support_local_sum_face_split_upper=agg('face_split_upper'),
  global_energy_aggregation_upper=glob,cache_source_sha256=pins['anchors'],field_npy_sha256=pins['field']),indent=2))

