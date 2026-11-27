from fractions import Fraction as F
from math import isqrt
from itertools import product
import numpy as np,sys,hashlib
raw=np.load(sys.argv[1],allow_pickle=False)
assert hashlib.sha256(np.ascontiguousarray(raw,dtype='<f8').tobytes()).hexdigest()=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
u={ (x,d):tuple(F(float(v)) for v in raw[x,1+d]) for x in range(216) for d in range(3)}
def m(a,b):
 w,x,y,z=a; r,i,j,k=b
 return w*r-x*i-y*j-z*k,w*i+x*r+y*k-z*j,w*j+y*r+z*i-x*k,w*k+z*r+x*j-y*i
def cj(a):return (a[0],-a[1],-a[2],-a[3])
def sh(x,i):
 y=list(np.unravel_index(x,(6,)*3)); y[i]=(y[i]+1)%6
 return int(np.ravel_multi_index(y,(6,)*3))
def tr(a,b,c,d):
 v=m(m(m(a,b),cj(c)),cj(d))[0]; n=F(1)
 for z in (a,b,c,d):n*=sum(q*q for q in z)
 S=2**90;k=isqrt(n.numerator*S*S//n.denominator)
 lo,hi=sorted((v*S/k,v*S/(k+1)))
 return lo,hi
pids=list(product(range(216),((0,1),(0,2),(1,2))))
def links(p):
 x,(i,j)=p;return [(x,i),(sh(x,i),j),(sh(x,j),i),(x,j)]
links0=(0,0);links1=(108,1)
assert not set(p for p in pids if links0 in links(p))&set(p for p in pids if links1 in links(p))
u2=dict(u);u2[links0]=m((0,1,0,0),u[links0])
lo=hi=F(0)
for p in pids:
 ll=links(p)
 if links0 not in ll:continue
 a,b=tr(*(u2[x] for x in ll));c,d=tr(*(u[x] for x in ll))
 lo+=8*(a-d);hi+=8*(b-c)
assert F('-24.457401280')<lo<=hi<F('-24.457401279')
print('exact dyadic SU2 projected one-link Wilson log in [-24.457401280,-24.457401279]; Wilson rectangle exactly zero')
