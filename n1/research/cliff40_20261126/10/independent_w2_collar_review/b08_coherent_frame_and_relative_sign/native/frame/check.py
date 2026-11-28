from fractions import Fraction as F
from itertools import product
N=36;vs=N**3;K=vs//2
assert F(27,10)**28>2**40
assert 6*N<2**8 and F(3*N,2**(39*K))<F(1,2)
bad_temporal=39*K-8
bad_spatial=40*vs-37
assert bad_temporal==909784 and bad_spatial==1866203
# bound two-leaf mark from wrong relative time layer, wrong static spatial parity,
# and at most two referenced stars.
assert F(2,2**120)*2+F(2,2**min(bad_temporal,bad_spatial))*2<F(1,2**117)
# A constructive sign frame on all true local labeled faces given geometric incidence.
R=4
X=tuple(product(range(R),repeat=4))
def sh(x,k):return tuple((a+int(i==k))%R for i,a in enumerate(x))
def owner(x,i):return x if sum(x[1:])%2==0 else sh(x,i)
B=(1,-1,1,-1)
old={(x,i):((-1)**(x[0]+sum(owner(x,i)[1:])//2))*(1 if i==1 else B[x[0]]) for x in X for i in (1,2,3)}
def frame(W):
 a={};b={};st={}
 for (x,i),sg in W.items():
  key=(owner(x,i),i)
  if key in st and st[key]!=sg:return None
  st[key]=sg
 for s,i in st:
  t=s[0]
  if i==1:continue
  eps=st[s,i]*st[s,1]
  d=a if i==2 else b
  if t in d and d[t]!=eps:return None
  d[t]=eps
 if __import__('math').prod(a.values())!=1 or __import__('math').prod(b.values())!=1:return None
 star={s:st[s,1] for s,i in st if i==1}
 assert all(W[x,i]*star[owner(x,i)]*(1,a[x[0]],b[x[0]])[i-1]==1 for x,i in W)
 return a,b,star
assert frame(old)
first=next(iter(old));bad=dict(old);bad[first]*=-1
assert frame(bad) is None
print(dict(N=N,preferred_layer_error='2^-'+str(bad_temporal), preferred_spatial_error='2^-'+str(bad_spatial),
             selected_star_relative_flip='2^-120',marked_two_leaf_error_multiplier='2^-117',
             true_geometric_labels_verified=True))
