# Exact rational audit of the original anti-Hermitian nearest-neighbor
# block count; not a substitute for the analytic proof.
from fractions import Fraction as F
from itertools import product
# Pauli i basis from ActualFiniteSU2OverlapU01; adjoint SO(3) of rational
# unit quaternions is an orthogonal matrix. Include nontrivial links.
qs=[(F(1),F(0),F(0),F(0)),(F(3,5),F(4,5),F(0),F(0)),
    (F(1,2),F(1,2),F(1,2),F(1,2)),(F(0),F(3,5),F(0),F(4,5))]
def adj(q):
    w,x,y,z=q
    return [[1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w)],
            [2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w)],
            [2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y)]]
def transpose(A): return list(map(list, zip(*A)))
def vmul(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
# Nonzero spin Gamma entries in source: (row,col,real,imag)
gammas=[[(0,3,0,-1),(1,2,0,-1),(2,1,0,1),(3,0,0,1)],
 [(0,3,-1,0),(1,2,1,0),(2,1,1,0),(3,0,-1,0)],
 [(0,2,0,-1),(1,3,0,1),(2,0,0,1),(3,1,0,-1)],
 [(0,2,1,0),(1,3,1,0),(2,0,1,0),(3,1,1,0)]]
for q in qs:
    R=adj(q)
    assert vmul(R,transpose(R))==[[int(i==j) for j in range(3)] for i in range(3)]
def link(x,mu): return adj(qs[(sum((i+1)*v for i,v in enumerate(x))+mu)%len(qs)])
def dst(x,mu,sg,n): return tuple((v+sg)%n if i==mu else v for i,v in enumerate(x))
def seam(x,mu,n,all_axes): return -1 if x[mu]==n-1 and (all_axes or mu==3) else 1
for n in [3,4,6]:
  for all_axes in [False,True]:
    total=F(0); sites=0
    for x in product(range(n),repeat=4):
      seen=set(); sites+=1
      for mu,sg in product(range(4),[1,-1]):
        y=dst(x,mu,sg,n); assert y not in seen; seen.add(y)
        mat=link(x,mu) if sg==1 else transpose(link(y,mu))
        sign=seam(x if sg==1 else y,mu,n,all_axes)*sg
        # no block collision; spin and color are exact tensor product.
        block=sum((sign*a*mat[i][j])**2+(sign*b*mat[i][j])**2
                  for _,_,a,b in gammas[mu] for i,j in product(range(3),repeat=2))
        assert block==12
        total+=block
      assert len(seen)==8
    d=12*sites
    assert total==8*d
    print(f'PASS n={n} all_axes={all_axes} HS²={total} d={d}')
