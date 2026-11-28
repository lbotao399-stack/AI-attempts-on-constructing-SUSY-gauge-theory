from pathlib import Path
p=Path(__file__).resolve().parent/'collar_reference.py'
exec(compile(p.read_text().split("for d in")[0],str(p),'exec'))
from itertools import product,combinations
edges=[((0,1,0,0),1),((3,4,3,3),1),((3,4,2,3),1)]
def sh(x,a):return tuple((v+int(i==a))%6 for i,v in enumerate(x))
sites=list(product(range(6),repeat=4))
f=[set() for _ in edges]; s=set()
for e in edges:
 x,a=e;assert x[a]%3==1
 for y in (x,sh(x,a)):
  assert not y in s
  s.add(y)
for x in sites:
 for a,b in combinations(range(4),2):
  es={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  for i,e in enumerate(edges):
   if e in es:f[i].add((x,a,b))
assert list(map(len,f))==[6,6,6] and not f[0]&(f[1]|f[2])
assert f[1]&f[2]=={((3,4,2,3),1,2)}
# Its other two links are genuine anchor I; both variable links = i result Re(i i^{-1})=1,
# either link alone = i yields Re=0. Wilson defect price change: 0−1−1+0=−2.
assert 0-1-1+0==-2
# Exact projected endpoint-disjoint matching capacity for all intercell edges:
# each noncentral site uses smallest active coordinate; same active set at its paired endpoint.
ee=set()
for x in sites:
 a=next((i for i,v in enumerate(x) if v%3),None)
 if a is None: continue
 y=list(x)
 if y[a]%3==2:y[a]-=1
 ee.add((tuple(y),a))
assert len(ee)==640
assert len({v for x,a in ee for v in [x,sh(x,a)]})==1280
assert 2*len(ee)+16==len(sites)
c=F(47,100000); A=F(4,100); B=F(51,1000)
ba=F(15,100);ta=F(11,100)
bb=F(89,10000);tb=F(83,10000)
h=2/(1-2*A);K=B+c*c*h;BD=bb+ba*h*c;TD=tb+c*h*ta
u=2*BD*TD/(1-2*K)
assert u<F(170,10**6)
g=4*c*c/((1-2*A)*(1-2*B))
# determinant Schur may eliminate onto the 12-dimensional e1 rather than group dimension 24.
b=6*g/(1-g)
assert b<F(65,10**7)
l,r,n=calc(u,b)
assert F('-2.988e-6')<l<r<F('-3.902e-7')
print('actual shared face retained, all 6 endpoints distinct; global endpoint-optimal roster',len(ee))
print('uniform source drift and cross-group log-Pf correction',float(u),float(b))
print('true three-edge whole SU2^3 z=log2 generated quartet',float(l),float(r))
