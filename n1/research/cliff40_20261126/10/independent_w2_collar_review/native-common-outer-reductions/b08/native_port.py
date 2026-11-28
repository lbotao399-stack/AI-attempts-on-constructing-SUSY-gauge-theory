from receiver import *
from wilson_gauge import geometry,adjoint
from port import *
from fractions import Fraction as F
import time,json
T=time.monotonic();N=18;V=N**4; m=float(F(-1,1259712)); q,nex,prev=geometry(N)
gx=q[:,1:].T
u=np.zeros((V,4,4));u[:,:,0]=1
odd=lambda x:np.where(x==1,1,np.where(x==17,-1,0))
exp=odd(gx[0])*np.where(gx[1]==0,1,np.where(gx[1]==17,-1,0))*odd(gx[2])
d=F(1,10**7);u[exp!=0,2,0]=float((1-d*d)/(1+d*d));u[:,2,3]=exp*float(2*d/(1+d*d))
s=F(1,10**6);loc=lambda x:np.ravel_multi_index(x,(N,)*4)
for j in range(3):
 x=[0]*4;x[j+1]=1;u[loc(x),0,0]=-1
u[loc((0,1,0,0)),0]=(float(-(1-s*s)/(1+s*s)),0,0,float(2*s/(1+s*s)))
Aq,tt,mat=native_setup(u,(q,nex,prev),m)
x=0;y=int(nex[0,0])
I3=np.eye(3);I4=np.eye(4)
eps=np.array([[0,1],[-1,0]]); C=np.block([[np.zeros((2,2)),eps],[eps,np.zeros((2,2))]])
def Cact(v):return np.einsum('ab,xbc->xac',C,v,optimize=False)
assert np.array_equal(C@C,-I4)
axes=[2*np.pi*np.arange(N)/N]*4
axes[0]=axes[0]+np.pi/N
co=[np.cos(z).reshape((1,)*i+(N,)+(1,)*(3-i)) for i,z in enumerate(axes)]
si=[np.sin(z).reshape((1,)*i+(N,)+(1,)*(3-i)) for i,z in enumerate(axes)]
aa=4+m-sum(co);den=aa**2+sum(z*z for z in si)
phase=np.exp(-1j*np.pi*np.arange(N)/N).reshape(N,1,1,1,1,1)
def free(v):
 f=np.fft.fftn(v.reshape((N,)*4+(4,3))*phase,axes=(0,1,2,3))
 z=aa[...,None,None]*f
 for j,G in enumerate(w.GAMMA):
  z-=1j*si[j][...,None,None]*np.einsum('ab,...bc->...ac',G,f,optimize=False)
 return (np.fft.ifftn(z/den[...,None,None],axes=(0,1,2,3))*phase.conj()).reshape(V,4,3)
Rs=adjoint(u); rr,ii=np.where(np.any(Rs!=I3,axis=(-2,-1)))
moves=[]
for i,j in zip(rr,ii):
 h=int(nex[i,j]);Q=Rs[i,j]-I3
 M,L=w.PROJECTORS[2*j:2*j+2]
 moves.append((int(i),h,M,L,Q))
def delta(v):
 out=np.zeros_like(v)
 for i,j,M,L,Q in moves:
  out[i]-=M@v[j]@Q.T
  out[j]-=L@v[i]@Q
 return out
def solve_A(b):
 if b.shape==(V,4,3):
  r=-Cact(b); ans=term=free(r)
  for _ in range(3):
   term=-free(delta(term));ans=ans+term
  dd=mat(ans[...,None])[...,0]-r
  e=float(np.sqrt(np.sum(np.abs(dd)**2)))
  assert e<2e-12,e
  errors.append(e)
  return ans
 raise ValueError()
pind=[(x,k,c) for k in (0,1) for c in range(3)]+[(y,k,c) for k in (2,3) for c in range(3)]
pv=tuple(map(np.array,zip(*pind)))
def tp(v):return v[pv]
def inner(a,b):return np.sum(a*b)
def skew(g):return (g-g.T)/2
errors=[];Z=[]
for ij in pind:
 a=np.zeros((V,4,3),complex);a[ij]=1
 Z.append(solve_A(a))
g=skew(np.stack([tp(v) for v in Z],axis=1))
origin=np.where((tt==0)[:,None,None],Aq,0)
left0=origin.conj();right0=Cact(origin)
sol_l0,sol_r0=solve_A(left0),solve_A(right0)
pack={}
for t in (4,5,6):
 sink=np.where((tt==t)[:,None,None],Aq,0)
 left=sink.conj(); right=Cact(sink)
 f=-np.array([inner(left,z) for z in Z])
 r=-np.array([inner(right,z) for z in Z])
 p0=inner(left,sol_r0);q0=-inner(right,sol_l0)
 Bp=np.array([[0,p0],[-p0,0]])
 Bq=np.array([[0,q0],[-q0,0]])
 pack[t]=([np.stack((f,tp(sol_r0)),axis=-1),Bp],[np.stack((tp(sol_l0),r),axis=-1),Bq])
def read(q):
 R=adjoint(np.asarray(q))
 block=np.kron((-C@w.PROJECTORS[0])[:2,2:],R-I3)
 B=np.block([[np.zeros((6,6)),block],[-block.T,np.zeros((6,6))]])
 norm=pf(compressed(g,B))
 ret=[]
 for t in (4,5,6):
  v,z=(pf(compressed(g,B,h,c)) for h,c in pack[t])
  ret.append(float((z-v).real/2))
 return norm,ret
v=read([1,0,0,0]);u=read([0,1,0,0]);o=read([.6,.8,0,0])
ref=[3.444072377806732e-20,8.849499512863735e-21,2.3571525144555897e-21]
for p,n in (v,u,o):
 assert abs(p.imag)<1e-13 and p.real>.8
 for a,b in zip(n,ref):assert abs(a/p.real-b)<1e-32
print(json.dumps(dict(native_signed_24_26_pf_port_nonzero_marks=True,actual_N=N,anchor_rhs=len(errors),max_actual_full_hop_residual=float(max(errors)),marks_at_three_selected_links=[dict(relative_pf=p.real,unnormalized_relative_marks=n) for p,n in (v,u,o)],actual_anonymous_outer_moment=False,wall_seconds=time.monotonic()-T),indent=2))
