"""Finite exact checks, not a proof of the analytic Wilson estimates."""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import defaultdict

I = tuple(tuple(F(i == j) for j in range(3)) for i in range(3))
T = lambda a: tuple(zip(*a))
tr = lambda a: sum(a[i][i] for i in range(3))
def mm(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in T(b)) for r in a)
def sub(a,b):
    return tuple(tuple(x-y for x,y in zip(r,s)) for r,s in zip(a,b))
def scale(n,a):
    return tuple(tuple(n*x for x in r) for r in a)
def cross(x,y):
    return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def det(a):
    return sum(x*y for x,y in zip(a[0],cross(a[1],a[2])))
def inv(a):
    d=det(a); assert d
    return scale(1/d,T(tuple(cross(a[(i+1)%3],a[(i+2)%3]) for i in range(3))))
def rot(q):
    w,x,y,z=q
    n=w*w+x*x+y*y+z*z
    return scale(F(1,n),((n-2*y*y-2*z*z,2*x*y-2*z*w,2*z*x+2*y*w),
                         (2*x*y+2*z*w,n-2*z*z-2*x*x,2*y*z-2*x*w),
                         (2*x*z-2*y*w,2*y*z+2*x*w,n-2*x*x-2*y*y)))
def adjoint_frame(P,Q):
    A=scale(F(1,2),sub(P,T(P))); B=scale(F(1,2),sub(Q,T(Q)))
    C=sub(mm(A,B),mm(B,A))
    vs=[(Z[2][1],Z[0][2],Z[1][0]) for Z in (A,B,C)]
    assert cross(*vs[:2])==vs[2]
    return T(vs),(A,B,C)
def sensor(R,U,S):
    return mm(mm(T(R),U),S)
rng=Random(2055)
def draw():
    return rot(tuple(rng.randrange(1,15) for _ in range(4)))
matrix_checks=0
for _ in range(40):
    P,Q,J,K,U,L,R=[draw() for _ in range(7)]
    B,tx=adjoint_frame(P,Q); D,ty=adjoint_frame(J,K)
    assert det(B)>0 and det(D)>0
    G,H,Z=sensor(B,I,B),sensor(B,U,D),sensor(D,I,D)
    assert mm(mm(H,inv(Z)),T(H))==G
    B1,_=adjoint_frame(mm(mm(L,P),T(L)),mm(mm(L,Q),T(L)))
    D1,_=adjoint_frame(mm(mm(R,J),T(R)),mm(mm(R,K),T(R)))
    assert B1==mm(L,B) and D1==mm(R,D)
    assert sensor(B1,mm(mm(L,U),T(R)),D1)==H
    assert mm(mm(B,inv(G)),mm(H,inv(D)))==U
    for i,j in product(range(3),repeat=2):
        assert H[i][j]==-F(1,2)*tr(mm(mm(mm(tx[i],U),ty[j]),T(U)))
        matrix_checks+=1

# Fixed-vertex inward plaquette selection, exclusive edges at corners
# in a rectangular piece; boxes lifted across seams have the same proof.
corner_checks=0
for sz in [(2,2,2,2),(3,3,7,3),(4,6,2,2),(8,2,2,5)]:
    def shift(v,i):
        w=list(v); w[i]+=1 if v[i]==0 else -1; return tuple(w)
    for x in product(*(range(k) for k in sz)):
        def face(i,j):
            u=shift(x,i); v=shift(x,j); w=shift(u,j)
            assert w==shift(v,i)
            return {frozenset(z) for z in ((x,u),(u,w),(w,v),(v,x))}
        p=face(0,1); q=face(0,2)
        assert len(p-q)==3 and len(q-p)==3 and len(p&q)==1
        corner_checks+=1

def risk(w,group,values):
    d=defaultdict(list)
    for k,(s,t) in enumerate(zip(group,values)): d[s].append((w[k],t))
    val=0
    for xs in d.values():
        z=sum(x for x,t in xs)
        mean=sum(x*t for x,t in xs)/z
        val+=sum(x*(t-mean)**2 for x,t in xs)
    return val
risk_checks=0
for _ in range(300):
    n=20
    vals=[F(rng.randrange(-5,6),5) for _ in range(n)]
    g=[rng.randrange(7) for _ in range(n)]; h=[x//3 for x in g]
    def law():
        w=[rng.randrange(1,26) for _ in range(n)];return [F(x,sum(w)) for x in w]
    u,v=law(),law()
    tv=sum(abs(x-y) for x,y in zip(u,v))/2
    d=risk(u,h,vals)-risk(u,g,vals); r=risk(v,h,vals)-risk(v,g,vals)
    assert d>=0 and r>=0 and abs(r-d)<=8*tv
    risk_checks+=1
assert 4-64//2==-28 and 2*4+8*64-2*400==-280
assert 3+1-20==-16 and 6-20<0 and (3+F(1,2)-20)<-1
print(f"PASS {matrix_checks} rational trace entries / 40 full moving frames; "
      f"{corner_checks} guarded vertices, {risk_checks} exact risk transfers; clocks checked.")
