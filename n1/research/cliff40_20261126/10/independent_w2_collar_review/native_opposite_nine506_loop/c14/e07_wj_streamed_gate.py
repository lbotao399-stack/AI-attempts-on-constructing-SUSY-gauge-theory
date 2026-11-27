from pathlib import Path
from decimal import Decimal as D
import numpy as np
def d(x):return D(str(float(x)))
a=np.load('e07_wj_streamed_gram.npz'); b=np.load('e07_native_wj_antisym_tensor.npz')
assert int(a['row'])==8 and int(a['n'])==84240 and int(b['case'])==2
theta=b['Theta']; row,col=np.triu_indices(24,1); ix=np.zeros((24,24),int);ix[row,col]=np.arange(len(row))
I,J,K,L=b['indices']
pairs=[(ix[I,J],ix[K,L],1),(ix[I,K],ix[J,L],-1),(ix[I,L],ix[J,K],1)]
W=np.zeros((len(row),len(row)),complex)
for i,j,s in pairs: W[i,j]=W[j,i]=s*theta/2
assert np.max(np.abs(W-W.T))==0
def norm_upper(A):
 U,s,V=np.linalg.svd(A,full_matrices=False)
 mm=lambda X,Y:np.einsum('ij,jk->ik',X,Y,optimize=False)
 e=np.linalg.norm(mm(U*s,V)-A)
 a=np.linalg.norm(mm(U.conj().T,U)-np.eye(len(s)))
 b=np.linalg.norm(mm(V,V.conj().T)-np.eye(len(s)))
 assert e<1e-9 and max(a,b)<1e-9
 return min(np.linalg.norm(A),np.linalg.norm(A,ord=1),s[0]*np.sqrt((1+a+1e-10)*(1+b+1e-10))+e+1e-10)+1e-10
op=norm_upper(W)
print('verified charge-W weight spectral cap',op,'Frobenius',np.linalg.norm(W),'row absolute cap',np.linalg.norm(W,ord=1))
for name,j,g,kv in (('N',0,a['GS'],a['K1']),('D scalar degree2',1,a['GD'],a['K2'])):
 c=np.einsum('i,i->',theta,kv,optimize=False)
 tr=np.einsum('ij,ji->',W,g,optimize=False)
 assert abs(c-tr)<1e-20
 kf=d(np.linalg.norm(kv))
 bud=a['budget']
 er=[d(op)*d(bud[j+2]),D('3e-4')*kf, D('2e-10')*d(np.linalg.norm(W))*d(bud[j]),D('1e-27')]
 rad=sum(er)
 real=d(c.real); assert abs(c.imag)<1e-20
 print(name,'raw paired signed common D block center',real,'wedge dual Frobenius',kf,'partition error input/theta/round/pad',er,'interval',[real-rad,real+rad],'signed norm fraction',kf/(D(3)*d(bud[j])))
# Physically coupled 0+4 transport: an even DD correction and the actual sign-safe joint Pf tilt.
vC=D('1.50'); vD=D('1.92'); x=D('.0241'); K=vC*vD*x*x
rho=(D(8)*K/(1-K)).exp()-1
cc=D(8)/(1-K)*(D(8)*K/(1-K)).exp()
# On the positive actual WJ compact rule E||E_D||²<=.483, with checked 1.23 maximum on its 48-node rule..
b2=D('.483')/(1-D('1.23')*D('.29'))**2
b1=b2.sqrt(); b3=vD*b2; A=(2-K)/(1-K)**2
ddyn=36*A*x*x*vC*b3*(1+rho)/(1-rho)
tilt=36*cc*x*x*vC*(b3+b1*b2)/(1-rho)
from e07_wj_radial_recheck import wx,wt
assert min(wx)>0 and max(4*(1-w*w) for w in wx)<D('1.23')**2
theta_cross=ddyn+tilt
print('actual C×WJ even-transport Θ_D cap norm, PF tilt separate',ddyn,tilt,theta_cross,'rho',rho,'actual β² cap',b2)
for name,j in [('N',0),('D',1)]:
 kf=d(np.linalg.norm(a['K1' if j==0 else 'K2']))
 δk=D(3)*d(a['budget'][j+2])+D('6e-10')*d(a['budget'][j])
 rr=theta_cross*(kf+δk)
 print(name,'same original coupled 0+4 transport radius',rr,'does not cover mixed odd/2+2 or 4+0 block')
