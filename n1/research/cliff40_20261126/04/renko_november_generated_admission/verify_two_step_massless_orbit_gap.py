"""Exact finite controls for the alignment algebra, not a physical Haar simulation."""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod

I=((F(1),F(0),F(0)),(F(0),F(1),F(0)),(F(0),F(0),F(1)))
def add(A,B):return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def scale(A,s):return tuple(tuple(s*x for x in a) for a in A)
def tr(A):return sum(A[i][i] for i in range(3))
def T(A):return tuple(tuple(A[j][i] for j in range(3)) for i in range(3))
def mul(A,B):return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
def det(A):
    a,b,c=A[0];d,e,f=A[1];g,h,i=A[2]
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def adj(A):
    return tuple(tuple(A[(j+1)%3][(i+1)%3]*A[(j+2)%3][(i+2)%3]-A[(j+1)%3][(i+2)%3]*A[(j+2)%3][(i+1)%3] for j in range(3)) for i in range(3))
# Cyclic complements already include alternating cofactor signs.
G=[]
for p in permutations(range(3)):
    for signs in product((-1,1),repeat=3):
        R=tuple(tuple(F(signs[i] if j==p[i] else 0) for j in range(3)) for i in range(3))
        if det(R)==1:G.append(R)
assert len(G)==24
zero=scale(I,F(0))
def avg(xs):return scale(sum_mats(xs),F(1,len(xs)))
def sum_mats(xs):
    A=zero
    for B in xs:A=add(A,B)
    return A
assert avg(G)==zero
ortho=0
for a,b,c,d in product(range(3),repeat=4):
    assert sum(R[a][b]*R[c][d] for R in G)==F(8 if a==c and b==d else 0)
    ortho+=1
Bs=[zero,I,scale(I,F(-1,3))]
for i in range(12):
    Bs.append(scale(add(add(G[i],G[(3*i+5)%24]),G[(7*i+9)%24]),F(1,3)))
# -I/3 belongs to convex SO3 via the three half-turns about Cartesian axes.
halves=[R for R in G if all(R[i][j]==0 for i in range(3) for j in range(3) if i!=j) and tr(R)==-1]
assert avg(halves)==scale(I,F(-1,3))
detid=0
for B,R in product(Bs,G):
    assert mul(B,adj(B))==scale(I,det(B))
    assert det(add(I,mul(B,R)))==1+det(B)+tr(mul(add(B,T(adj(B))),R))
    detid+=1
avgcases=witness=0
for i in range(len(Bs)):
    B,C=Bs[i],Bs[(7*i+3)%len(Bs)]
    vals=[]
    for R in G:
        v=[det(add(add(I,mul(B,R)),mul(C,S))) for S in G]
        assert sum(v)/24==det(add(I,mul(B,R)))+det(C)
        vals+=v;avgcases+=1
    assert any(x!=0 for x in vals);witness+=1
# Triple-rotation determinant conditional average (one held rotation).
for B,C,D in ((Bs[2],Bs[5],Bs[8]),(Bs[4],Bs[10],Bs[12])):
    found=False
    for R in G[::4]:
        v=[det(add(add(add(I,mul(B,R)),mul(C,S)),mul(D,T0))) for S,T0 in product(G,repeat=2)]
        assert sum(v)/len(v)==det(add(I,mul(B,R)))+det(C)+det(D)
        found=found or any(x!=0 for x in v);avgcases+=1
    assert found;witness+=1
# Improper -I is exactly the forbidden obstruction.
assert all(det(add(I,scale(R,F(-1))))==0 for R in G)
# Actual local index, path-weight and scalar energy constants.
assert 3**8*F(1,3**5)==27
assert (3**4-1)==80 and 12*9**4==78732
scalar=0
for a,s,t in product((F(1,3),F(1,5),F(2,7)),range(5),range(5)):
    b=162;C1=1+27/a;C2=27*(b/a+3+4)
    K=max(2*C1*C1,4*C2*C2);v=C1*s+C2*t
    assert v*v<=K*(s*s+F(t*t,2));scalar+=1
caps=0
for P in product(range(3),repeat=3):
    if not sum(P):continue
    for w in product((F(1,2),F(1),F(2)),repeat=3):
        lo,hi=min(w),max(w)
        Z=sum(p0*w0 for p0,w0 in zip(P,w))
        for mask in range(1,8):
            ids=[i for i in range(3) if (mask>>i)&1]
            a=F(sum(P[i] for i in ids),sum(P))
            actual=sum(P[i]*w[i] for i in ids)/Z
            assert actual>=a*lo/hi;caps+=1
print(f"PASS {ortho} signed-rotation orthogonality + {detid} determinant identities + {avgcases} conditional determinant averages + {witness} alignment witnesses + {scalar} energy + {caps} finite nonnegative cap-tariff controls; improper negative control PASS")