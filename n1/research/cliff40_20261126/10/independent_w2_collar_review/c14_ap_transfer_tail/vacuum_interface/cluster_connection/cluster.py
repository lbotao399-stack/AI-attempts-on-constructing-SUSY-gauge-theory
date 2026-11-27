import pathlib,runpy,numpy as np
from fractions import Fraction as F
assert F(145,128)>F(17,16)**2
assert F(145,128)-F(17,16)**2==F(1,256)
v=runpy.run_path(str(pathlib.Path(__file__).with_name('check.py')))
print('two mode exact:',F(145,128),'>',F(17,16)**2)
G,J,k=v['G'],v['J'],v['k']
x=np.r_[0:3,6:9,12:15,18:21];y=np.r_[3:6,9:12,15:18,21:24]
take=lambda p,q,M:G[np.ix_(p,q)] if M is G else M[np.ix_(p,q)]
xx,yy,xy=take(x,x,G),take(y,y,G),take(x,y,G)
dx=take(x,x,J)/( -2*k);dy=take(y,y,J)/( -2*k)
hx,hy=dx+xx,dy+yy
# Use scipy BLAS for matrix products on this Mac.
from scipy.linalg.blas import zgemm
def prod(A,B):return zgemm(1,A,B)
def hlog(a,b):return .5*(np.linalg.slogdet(a)[1]-np.linalg.slogdet(b)[1])
z=prod(np.linalg.solve(hy,xy.T),np.linalg.solve(hx,xy))
sl=.5*np.linalg.slogdet(np.eye(12)+z)[1]
ll=(hlog(hx,dx),hlog(hy,dy))
assert abs(sl+sum(ll)-v['exact_log'])<1e-12
hbound=(2*k)+(2*k)**2/(1-6*k)
g=np.linalg.norm(xy,2)
zbound=hbound*hbound*g*g
print('distance 3: per-site ratios',np.exp(ll),'connected log',sl,'connected ratio',np.exp(sl),
      'cross inverse numerical 2-norm',g,'pointwise z upper if rounded outward',zbound,
      'numerical cross-block log envelope',-6*np.log1p(-zbound))
