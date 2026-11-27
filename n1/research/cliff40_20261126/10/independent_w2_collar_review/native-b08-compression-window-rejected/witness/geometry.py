from fractions import Fraction as F
from collections import Counter
from itertools import product
import json
N=18;o=(0,0,0)
def shift(x,i,k=1):
 y=list(x); y[i]=(y[i]+k)%N;return tuple(y)
def leaf(x,steps):
 z=x; out=[]
 for i,s in steps:
  new=shift(z,i,s);out.append((z if s==1 else new,i,s));z=new
 assert z==x and len({q[:2] for q in out})==4
 return out
def clover(x,i=0,j=1):
 a=(i,1);b=(j,1);A=(i,-1);B=(j,-1)
 return [leaf(x,l) for l in [(a,b,A,B),(b,A,B,a),(A,B,a,b),(B,a,b,A)]]
def deg(c): return Counter(q[:2] for q in c)
def footprint(i):
 cs=[clover(o),clover(shift(o,i))];edge=(o,i);deg_h=0
 for x,y in product(*cs):
  z=deg(x)+deg(y)+Counter({edge:2})
  deg_h=max(deg_h,max(z.values()))
 return {'links':len(set(q[:2] for c in cs for l in c for q in l)|{edge}),'max_link_degree':deg_h}
assert footprint(0)=={'links':17,'max_link_degree':4}
assert footprint(2)=={'links':25,'max_link_degree':2}
a,p,q,m=F(1,5),F(1,7),F(-1,9),F(-1,1259712)
dp,dq=2*(a-p),2*(a-q)
assert 3*(4+m)*a-6*p-3*q==3*(1+m)*a+3*dp+F(3,2)*dq
r={'B_coefficients':['3*(1+m)','3','3/2'],'parallel':footprint(0),'perp':footprint(2),'direct_original_beta8_measurement':False}
print(json.dumps(r,indent=2))
