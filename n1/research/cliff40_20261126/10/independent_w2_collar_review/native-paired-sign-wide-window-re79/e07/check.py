from itertools import product
from fractions import Fraction as Q
from math import factorial
import json
L=6; sites=list(product(range(L),repeat=3))
mv=lambda p,i:tuple((x+(j==i))%L for j,x in enumerate(p))
ed=lambda x,y:frozenset((x,y))
line={ed((a,0,0),((a+1)%L,0,0)) for a in range(L)}
sq=[]
for x in sites:
 for i,j in ((0,1),(0,2),(1,2)):
  a,b=mv(x,i),mv(x,j); c=mv(a,j)
  sq.append({ed(x,a),ed(a,c),ed(c,b),ed(b,x)})
assert len(sq)==648 and max(len(p&line) for p in sq)==1
assert sum(bool(p&line) for p in sq)==24
assert all(len(p&q)<=1 for i,p in enumerate(sq) for q in sq[:i])
for p in sq:
 S=p&line
 for q in sq:
  if p is q:continue
  assert (p-q)-line
n=[Q(24)*Q(3,4)*Q(1,4),Q(24)*Q(3,4)*Q(3,4),Q(624)*Q(3,4)]
assert n==[Q(9,2),Q(27,2),Q(468)] and sum(n)==486
def it(j,k):return Q(4**(2*k+j),factorial(k)*factorial(j+k))
def ib(j,k=27):
 l=sum(it(j,m) for m in range(k+1)); r=Q(16,(k+2)*(k+j+2));return l,l+it(j,k+1)/(1-r)
scale=lambda j:(ib(j+1)[0]/ib(1)[1],ib(j+1)[1]/ib(1)[0])
a,b=scale(1),scale(2)
lower=n[0]/a[1]**8+n[1]/(a[1]**8*b[1])+n[2]/a[1]**10
upper=n[0]/a[0]**8+n[1]/(a[0]**8*b[0])+n[2]/a[0]**10
assert 3571<lower<upper<3572
assert Q(1,6)*a[0]**6/Q(3572)**5*Q(103,10**30)**6>Q(1,10**187)

print(json.dumps(dict(geometry={'clovers':len(sq),'one_shared':24,'disjoint':624},norm2_by_supported_links=[float(v) for v in n],matrix_prices=[float(sum(a)/2),float(sum(b)/2)],inverse_heat_norm2=[float(lower),float(upper)])))
