from receiver import *
from wilson_gauge import geometry
from fractions import Fraction as F
import json,time
T=time.monotonic(); N=18; geo=geometry(N); coords=geo[0]; times=coords[:,0]
m=F(-1,1259712); a=1+m
# Genuine periodic spatial Wilson field, with one opposite flux slice as a sign control.
u=np.zeros((N**4,4,4));u[:,:,0]=1
coeff=np.where(times==5,-1,1)
nphi=(coords[:,1]*coeff)%3
u[:,2,0]=np.where(nphi==0,1,-.5)
u[:,2,3]=(np.where(nphi==1,1,np.where(nphi==2,-1,0)))*np.sqrt(3)/2
B,tt,mat=native_setup(u,geo,float(m))
assert np.max(np.abs(B[:,:,:2]))<1e-14
bs=B.reshape(N,N**3,4,3)
assert np.max(np.abs(bs-bs[:,:1]))<1e-14  # actual spatial k=0 and neutral color, each time.
assert np.max(np.abs(bs[5]+bs[0]))<1e-14 and np.max(np.abs(bs[4]-bs[0]))<1e-14
den=a**N+1
def inv_temporal(t):
    if t==0:return (a**(N-1)/den,a**(N-1)/den)
    return (a**(N-t-1)/den,-a**(t-1)/den)
def solve(rhs):
    y=np.zeros_like(rhs)
    assert np.max(np.abs(rhs[tt!=0]))==0
    for t in range(N):
        hi,lo=inv_temporal(t)
        y[tt==t,:2]=float(hi)*rhs[tt==0,:2]
        y[tt==t,2:]=float(lo)*rhs[tt==0,2:]
    return y
def capture(rhs):
    global Y_saved
    Y_saved=solve(rhs)
    return Y_saved
r,err=eval_short(B,tt,mat,capture)
exact={}
for t,d in r.items():
    k=-3 if t==5 else 3
    p=f=k*inv_temporal(t)[1]
    q=k*inv_temporal(t)[0]
    ref=(q-p)/2
    assert abs(d['forward']-float(p))<1e-13
    assert abs(d['reverse']-float(q))<1e-13
    assert abs(d['raw']-float(ref))<1e-13
    exact[str(t)]=dict(matched_native_raw=d['raw'],fraction_truth_display=float(ref),forward=d['forward'].real,reverse=d['reverse'].real)
print(json.dumps(dict(native_N=N,m=str(m),volume=len(coords),original_dense_even_dim=6*len(coords),dense_complex128_bytes=16*(6*len(coords))**2,rhs_count=2,native_full_hop_residual_l2_f64=err,marks=exact,deterministic_one_field=True,ambient_T_traces=False,cpu_wall_seconds=time.monotonic()-T),indent=2))
