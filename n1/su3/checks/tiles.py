"""Open four-dimensional tree coordinates, curl projection and the rank-six polar array."""
from itertools import combinations, product
import numpy as np
from finite import close, adj, su3, rng

axes=range(4)
sites=list(product(range(3),repeat=4))
edges=[(x,i) for x,i in product(sites,axes) if x[i]<2]
faces=[(x,i,j) for x,(i,j) in product(sites,combinations(axes,2)) if x[i]<2 and x[j]<2]
tree=[e for e,(x,i) in enumerate(edges) if not any(x[i+1:])]
rest=[e for e in range(len(edges)) if e not in tree]
def move(x,i,k=1):
    return x[:i]+(x[i]+k,)+x[i+1:]
gradient=np.zeros((len(edges),81))
curl=np.zeros((len(faces),len(edges)))
for e,(x,i) in enumerate(edges):
    gradient[e,sites.index(move(x,i))]=1
    gradient[e,sites.index(x)]=-1
for f,(x,i,j) in enumerate(faces):
    for a,b,sign in [(i,j,1),(j,i,-1)]:
        curl[f,edges.index((x,a))]=sign
        curl[f,edges.index((move(x,b),a))]=-sign
assert not (curl@gradient).any()
bt=curl[:,rest]
assert np.linalg.matrix_rank(bt)==len(rest)==len(edges)-80
projection=bt@np.linalg.solve(bt.T@bt,bt.T)
lap=curl.T@curl+gradient@gradient.T
close(curl@np.linalg.inv(lap)@curl.T,projection)
eigs=[]
for i in axes:
    for p in sites:
        if p[i]: eigs.append(sum((0,1,3)[t] for t in p))
close(np.linalg.eigvalsh(lap),sorted(eigs))
clover=np.zeros((6,len(faces)))
for p,(i,j) in enumerate(combinations(axes,2)):
    x=(1,)*4
    for a,b in product((0,-1),repeat=2):
        clover[p,faces.index((move(move(x,i,a),j,b),i,j))]=.25
assert np.linalg.eigvalsh(clover@projection@clover.T).min()>1/384
def polar(y):
    u,s,v=np.linalg.svd(y,full_matrices=False)
    return u@v if s.min()>1e-10 else np.zeros_like(y)
y=rng.normal(size=(8,6))
p=polar(y)
close(p.T@p,np.eye(6))
assert np.linalg.matrix_rank(p@p.T)==6 and np.linalg.matrix_rank(y@y.T)==6
R=adj(su3(1))
O=np.linalg.qr(rng.normal(size=(6,6)))[0]
close(polar(R@y@O),R@p@O)
y[:,5]=y[:,1]
assert not polar(y).any()
print('OK | 3^4 open Hodge spectrum, transverse covariance, 8x6 polar and rank loss')
