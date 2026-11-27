from itertools import product
from fractions import Fraction as F
sites=list(product(range(6),repeat=4))
centers=set(product((0,3),repeat=4))
def s(x,j,d=1):return tuple((a+(d if k==j else 0))%6 for k,a in enumerate(x))
# Each coordinate is the unique center + d with d in {-1,0,1}.
q={((c+d)%6):(c,d) for c in (0,3) for d in (-1,0,1)}
parent={}
tree=set()
for x in sites:
 dx=tuple(q[t][1] for t in x)
 if x in centers: assert not any(dx); continue
 j=next(k for k,v in enumerate(dx) if v)
 v=s(x,j,-dx[j]); parent[x]=v
 label=(v,j) if dx[j]==1 else (x,j)
 assert label not in tree
 tree.add(label)
 assert tuple(q[t][0] for t in x)==tuple(q[t][0] for t in v)
for x in sites:
 y=x
 for _ in range(4):
    if y in parent:y=parent[y]
 assert y in centers
assert len(tree)==1280 and 4*len(sites)-len(tree)==3904
# Exact verify the mixture cumulance identity on a finite rational dual check.
p=F(2,7); q=1-p
X=[(F(1,3),(0,1,F(1,3))),(F(2,3),(1,-1,0))]
Y=[(F(3,4),(F(1,2),F(-1,4),1)),(F(1,4),(F(1,3),F(2,3),-1))]
E=lambda W, fun:sum(w*fun(x) for w,x in W)
mean=lambda W,i:E(W,lambda x:x[i])
cov=lambda W,i,j:E(W,lambda x:x[i]*x[j])-mean(W,i)*mean(W,j)
cum=lambda W:E(W,lambda x:(x[0]-mean(W,0))*(x[1]-mean(W,1))*(x[2]-mean(W,2)))
Z=[(p*f,x) for f,x in X]+[(q*f,x) for f,x in Y]
m=[mean(X,k)-mean(Y,k) for k in range(3)]
dc=lambda i,j:cov(X,i,j)-cov(Y,i,j)
rhs=p*cum(X)+q*cum(Y)+p*q*(m[0]*dc(1,2)+m[1]*dc(0,2)+m[2]*dc(0,1)+(1-2*p)*m[0]*m[1]*m[2])
assert cum(Z)==rhs
print("PASS original 16 trees, 1280 eliminated Haar gauges, 3904 residual links, exact cumulance mixture")

