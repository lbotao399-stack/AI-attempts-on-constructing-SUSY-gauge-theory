from receiver import *
from wilson_gauge import geometry
import json
from fractions import Fraction as F
N=18;m=F(-1,1259712);geo=geometry(N)
q,_,_=geo
u=np.zeros((N**4,4,4));u[:,:,0]=1
x1,x2,x3=q[:,1],q[:,2],q[:,3]
s1=lambda x:np.where(x==1,1,np.where(x==17,-1,0))
s2=lambda x:np.where(x==0,1,np.where(x==17,-1,0))
exp=s1(x1)*s2(x2)*s1(x3)*np.where(np.isin(q[:,0],(4,5,6)),-1,1)
a=F(1,10**7)
u[:,2,0]=np.where(exp!=0,float((1-a*a)/(1+a*a)),1)
u[:,2,3]=exp*float(2*a/(1+a*a))
p=F(1,10**6)
def loc(*x):return np.ravel_multi_index(x,(N,)*4)
for j in range(3):
 x=[0]*4;x[j+1]=1;u[loc(*x),0,0]=-1
u[loc(0,1,0,0),0]=(float(-(1-p*p)/(1+p*p)),0,0,float(2*p/(1+p*p)))
z=np.arange(N)*2*np.pi/N
wave=[z+np.pi/N,z,z,z]
c=[np.cos(x).reshape((1,)*i+(N,)+(1,)*(3-i)) for i,x in enumerate(wave)]
s=[np.sin(x).reshape((1,)*i+(N,)+(1,)*(3-i)) for i,x in enumerate(wave)]
aa=4+float(m)-sum(c);dd=aa**2+sum(x*x for x in s)
phase=np.exp(-1j* np.pi*np.arange(N)/N).reshape(N,1,1,1,1,1)
ys=[]
def solve(rhs):
 x=rhs[:,:,:,].reshape(N,N,N,N,4,3,2)[:,:,:,:,:,2,:]
 Y=np.fft.fftn(x*phase,axes=(0,1,2,3))
 num=aa[...,None,None]*Y
 for i,G in enumerate(w.GAMMA):
  num-=1j*s[i][...,None,None]*np.einsum('ha,...ar->...hr',G,Y,optimize=False)
 yy=np.fft.ifftn(num/dd[...,None,None],axes=(0,1,2,3))*phase.conj()
 ys.append(float(np.max(np.abs(yy[:,0,0,0]))))
 out=np.zeros(rhs.shape,complex);out[:,:,2,:]=yy.reshape(-1,4,2)
 return out
def run(qlink):
 u[0,0]=qlink
 B,tt,mat=native_setup(u,geo,float(m))
 assert np.max(np.abs(B[:,:,:2]))==0
 r,err=eval_short(B,tt,mat,solve)
 a=[r[t]['raw'] for t in (4,5,6)]
 assert max(a)<-1.12e-23
 return a,err
a,e=run((1,0,0,0))
b,f=run((0,1,0,0))
assert a==b
print(json.dumps(dict(actual_native_FFT_one_special_family=True,strong_and_exact_weak_selected_link_marks=[a,b],actual_field_full_rhs_residuals_f64=[e,f],spatial_origin_solution_roundoff=ys,ambient_native_integration=False),indent=2))
