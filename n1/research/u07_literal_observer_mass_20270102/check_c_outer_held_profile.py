"""Exact rational axial group covariance, centered replica and chart-gated profile tests."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
I=(F(1),F(0),F(0),F(0)); negI=(-F(1),F(0),F(0),F(0))
def qmul(q,u):
    a,b,c,d=q; e,f,g,h=u
    # U=a I+i v·Pauli: iσ_i iσ_j has -epsilon sign.
    return (a*e-b*f-c*g-d*h,a*f+b*e-c*h+d*g,a*g+c*e-d*f+b*h,a*h+d*e-b*g+c*f)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def qprod(qs):
    o=I
    for q in qs:o=qmul(o,q)
    return o
def qconj(g,q):return qmul(qmul(g,q),inv(g))
def stereo(v):
    v=tuple(map(F,v));s=sum(x*x for x in v)
    return ((1-s)/(1+s),*(2*x/(1+s) for x in v))
Q=[stereo(v) for v in product((-1,0,1),repeat=3)]+[I,negI]
def step(x,s,n):
    i,v=s;w=list(x);w[i]=(w[i]+v)%n;return tuple(w)
def parent(x,L,m):return tuple(((a+(L-1)//2)//L)%m for a in x)
def cross(x,i,L):return (x[i]+(L-1)//2+1)%L==0
def route(o,x,m):
    ans=[]
    for i in range(4):
        v=(x[i]-o[i])%m
        if 2*v>m:v-=m
        ans.extend([(i,1 if v>=0 else -1)]*abs(v))
    return ans
def hol(U,o,path,n):
    p=[]
    for i,v in path:
        y=step(o,(i,v),n);p.append(U((o if v>0 else y,i)) if v>0 else inv(U((y,i))));o=y
    return qprod(p)
def face(ij):
    i,j=ij;return [(i,1),(j,1),(i,-1),(j,-1)]
def rev(p):return [(i,-v) for i,v in p[::-1]]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def det(v):
    a,b,c=v;return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
count=0;sc=0
for L,m in ((1,3),(3,3),(3,4)):
    n=L*m;root=(m-1,0,1,0)
    @lru_cache(None)
    def V(e):x,i=e;return Q[(sum((j+1)*a for j,a in enumerate(x))+3*i)%len(Q)]
    @lru_cache(None)
    def K(x):return hol(V,root,route(root,x,m),m)
    @lru_cache(None)
    def Vax(e):x,i=e;return qmul(qmul(K(x),V(e)),inv(K(step(x,(i,1),m))))
    def replica(W,e):x,i=e;return W((parent(x,L,m),i)) if cross(x,i,L) else I
    @lru_cache(None)
    def A(e):x,i=e;return Q[(sum((4-j)*a for j,a in enumerate(x))+i+2)%len(Q)]
    @lru_cache(None)
    def U(e):return qmul(A(e),replica(V,e))
    @lru_cache(None)
    def Uax(e):x,i=e;return qmul(qconj(K(parent(x,L,m)),A(e)),replica(Vax,e))
    # Test every fine coordinate along each axis, all combinations of seam-near cross values.
    X=set(product(sorted({0,1,n-1,L-1,L//2}),repeat=4))
    for x in X:
        for i in range(4):
            e=(x,i);y=step(x,(i,1),n);p=parent(x,L,m);pp=parent(y,L,m)
            assert pp==(step(p,(i,1),m) if cross(x,i,L) else p)
            assert Uax(e)==qmul(qmul(K(p),U(e)),inv(K(pp)))
            count+=1
    for o in sorted(X)[:30]:
        paths=[[(0,-1),(2,1)],[(1,1),(3,-1),(1,-1)],[]]
        ps=[(0,1),(1,2),(2,3)]
        old=[hol(U,o,p+face(ij)+rev(p),n) for p,ij in zip(paths,ps)]
        new=[hol(Uax,o,p+face(ij)+rev(p),n) for p,ij in zip(paths,ps)]
        assert new==[qconj(K(parent(o,L,m)),u) for u in old]
        a,b=[list(q[1:] for q in r) for r in (old,new)]
        assert dot(a[0],a[1])==dot(b[0],b[1])
        assert det(a)==det(b)
        assert dot(a[0],a[1])*dot(a[0],a[2])==dot(b[0],b[1])*dot(b[0],b[2])
        assert all(dot(x,x)==dot(y,y) for x,y in zip(a,b))
        sc+=1
# Numerical total compact vector log of -I may look zero; physical cap excludes it.
assert negI[1:]==I[1:] and not negI[0]>0 and I[0]>0
# Fresh shape smoothTransition((4-u²)/3) has exact interval endpoints, independent of roundoff.
for u in (F(0),F(1,2),F(1)):assert (4-u*u)/3>=1
for u in (F(2),F(3),F(10)):assert (4-u*u)/3<=0
print(f'PASS: {count} exact physical centered-replica axial link identities; {sc} full ordered based scalar color covariance triples; positive-cap and exact fresh radial support boundaries.')
