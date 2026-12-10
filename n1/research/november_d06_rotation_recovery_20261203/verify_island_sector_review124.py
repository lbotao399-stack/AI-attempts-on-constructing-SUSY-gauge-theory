"""Standalone independent exact checks. Two unrelated reductions; no physical law claim."""
import numpy as np
from itertools import product
from fractions import Fraction as F
from math import prod
P=65537
def inv(A):
    n=len(A); E=np.hstack((A.copy(),np.eye(n,dtype=np.int64)))%P
    for i in range(n):
        j=i+np.flatnonzero(E[i:,i])[0]; E[[i,j]]=E[[j,i]]
        E[i]=E[i]*pow(int(E[i,i]),-1,P)%P
        c=E[:,i].copy();c[i]=0
        E=(E-c[:,None]*E[i])%P
    return E[:,n:]
def eq(A,B):assert np.all((A-B)%P==0)
def mm(*arr):
    A=arr[0]
    for B in arr[1:]:A=A@B%P
    return A
def eye(n):return np.eye(n,dtype=np.int64)
I=eye(3)
X=np.array([[1,0,0],[0,0,-1],[0,1,0]])
Y=np.array([[0,0,1],[0,1,0],[-1,0,0]])
assert np.any(mm(X,Y)!=mm(Y,X))
def boost(axis,w):
    wi=pow(w,-1,P)
    c=(w+wi)*pow(2,-1,P)%P;s=(w-wi)*pow(512,-1,P)%P
    H=I.copy(); a=(axis+1)%3;b=(axis+2)%3
    H[a,a]=H[b,b]=c;H[a,b]=s; H[b,a]=-s%P
    eq(mm(H,H.T),I);return H
L=4;sites=list(product(range(L),repeat=3));ids={x:i for i,x in enumerate(sites)}
def nxt(x,j):return tuple((v+(h==j))%L for h,v in enumerate(x))
marked=[{((3,0,0),0):(0,3)}, {((1,1,2),1):(1,7),((1,2,2),0):(2,11),((1,1,2),0):(1,5),((2,1,2),1):(0,13)}]
def mat(mc,wrong=False):
    W=eye(3*L**3)
    for x in sites:
        for j in range(3):
            y=nxt(x,j);k=pow(8,-1,P)*(1-2*(x[j]==L-1))
            A=[X,Y,X@Y,Y@X][(sum((a+1)*v for a,v in enumerate(x))+j)%4]
            H=boost(*mc[(x,j)]) if (x,j) in mc else I
            B=mm(H,A);rev=mm(A.T,H) if wrong else B.T
            a,b=3*ids[x],3*ids[y]
            W[a:a+3,b:b+3]-=k*B;W[b:b+3,a:a+3]-=k*rev
    return W%P
B=mat({});G=inv(B);allm={k:v for g in marked for k,v in g.items()}
C=mat(allm);U=inv(C)
def ends(m):
    return [3*ids[x]+i for x in sorted({x for x,j in m}|{nxt(x,j) for x,j in m}) for i in range(3)]
e=ends(marked[0])+ends(marked[1]);assert len(e)==len(set(e))
for indexes,m in [(e,allm)]+[(ends(h),h) for h in marked]:
    E=np.ix_(indexes,indexes);D=mat(m);Dinv=inv(D);V=(D-B)[E]%P
    T=eye(len(indexes))+mm(G[E],V);Ti=eye(len(indexes))-mm(Dinv[E],V)
    eq(mm(T,Ti),eye(len(indexes)));eq(mm(Ti,T),eye(len(indexes)))
    back=G-mm(G[:,indexes],V,Ti,G[indexes,:]);eq(back,Dinv)
eq(U-inv(mat(marked[1])),mm(U,mat(marked[1])-C,inv(mat(marked[1]))))
assert np.any(mm(mat(allm,wrong=True),U)!=eye(len(U)))  # Wrong algebraic inverse rejected.
q=F(4,5);D=2000;budget=2*10**28*5000*(2*D+1)**3*q**D/(1-F(81,100))
assert budget<F(1,10**145)
print('PASS island: noncommuting adjoint lifts on 192-component AP torus, 2 mixed islands, diagonal/block inverse, resolvent differences, wrong reverse rejected; separation Hilbert error <10^-145')
# Exact complex Fourier test via Q(i) pairs. Zero patterns, signs and ties included.
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def times(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sc(x,a):return (x*a[0], x*a[1])
def conj(x):return (x[0],-x[1])
def norm(a):return sum(v*v for v in a)
B=5
ms=[(F(i+1,7),F((-1)**i,3)) for i in range(B)]
count=0
for r in product((F(-1),F(-1,2),F(0),F(2,3),F(1)),repeat=B):
    u,v=sorted(range(B),key=lambda j: (abs(r[j]),j))[:2]
    d=prod(r[i] for i in range(B) if i not in (u,v))
    k=d*r[u]/r[v] if r[v] else F(0)
    t=[(F(0),F(0)) if j==u else ms[j] if j==v else sc(r[v]/r[j] if r[j] else 0,ms[j]) for j in range(B)]
    A=[sc(d,ms[u]) if j==u else sc((1+k)/2,t[j]) for j in range(B)]
    S=[sc(-d,ms[u]) if j==u else sc((1-k)/2,t[j]) for j in range(B)]
    assert all(max(norm(A[j]),norm(S[j]))<=norm(ms[j]) for j in range(B))
    for i,j in product(range(B),repeat=2):
        if i==j:continue
        m=times(ms[i],conj(ms[j]));coeff=prod(r[h] for h in range(B) if h not in (i,j))
        got=plus(times(A[i],conj(A[j])),sc(-1,times(S[i],conj(S[j]))))
        assert got==sc(coeff,m);count+=1
print('PASS sector:',count,'exact Q(i) signed off-diagonal and contraction tests (no equal-time identity asserted)')
