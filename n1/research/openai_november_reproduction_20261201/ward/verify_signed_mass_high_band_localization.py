from fractions import Fraction as Q
from itertools import product

def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def adj(A):
    return [list(col) for col in zip(*A)]
def tr(A):
    return sum(A[i][i] for i in range(len(A)))
def diag(v,q):
    return [[v[i]**q if i==j else Q(0) for j in range(len(v))] for i in range(len(v))]
def chain(*aa):
    z=aa[0]
    for a in aa[1:]: z=mul(z,a)
    return z
def hs2(A):
    return tr(mul(A,adj(A)))
def fmask(A,w):
    return [[x if w[i][j] else Q(0) for j,x in enumerate(row)] for i,row in enumerate(A)]

A=[[Q(0),Q(2),Q(-1)],[Q(4),Q(-2),Q(1)],[Q(1),Q(2),Q(3)]]
B=[[Q(1),Q(2),Q(-1)],[Q(2),Q(0),Q(4)],[Q(1),Q(-1),Q(3)]]
H=[[Q(3),Q(-1),Q(2)],[Q(-1),Q(3),Q(3)],[Q(2),Q(3),Q(-2)]]
checks=0
for base in [Q(2),Q(3),Q(4,3)]:
    n=24
    q=[-3,0,1]
    v=[base**k for k in q]
    X=lambda a:diag(v,a)
    for a,c in product(range(0,n+1,2), repeat=2):
        b=n-a-c
        if b<0: continue
        ordinary=tr(chain(H,X(a),A,X(b),adj(B),X(c)))
        mid=(a+c)//2
        M=chain(X((c-a)//2),H,X((a-c)//2))
        assert ordinary==tr(chain(M,X(mid),A,X(b),adj(B),X(mid)))
        checks+=1
        if max(a,c)<=n//2:
            G=chain(X(a),A,X(n//2-a))
            J=chain(X(c),B,X(n//2-c))
            assert ordinary==tr(chain(H,G,adj(J)))
            assert abs(ordinary)**2<=hs2(H)*hs2(G)*hs2(J)
            checks+=2
    for v0 in range(2,n-1,2):
        s=2
        for cutoff in range(0,5):
            P=fmask(A,[[abs(p-r)>cutoff for r in q] for p in q])
            S=lambda D,w:hs2(chain(X(w//2),D,X((n-w)//2)))
            assert S(P,v0)<=base**(-s*cutoff)*(S(A,v0+s)+S(A,v0-s))
            checks+=1
    for i,j,k in product(range(3),repeat=3):
        h=q[i]-q[j]
        a=q[j]-q[k]
        b=q[i]-q[k]
        for l,m in product(range(0,5),repeat=2):
            assert b-a==h
            assert not(abs(h)<=2*l and abs(a)>m and abs(b)<=m-2*l)
            assert not(abs(h)>2*m and abs(a)<=m and abs(b)<=m)
            checks+=3
print(f"{checks} exact two-arc factorizations, exponential spectral estimates and triangular-support checks")

more=0
for base in [Q(2),Q(3),Q(4,3)]:
    for i,j,k in product(range(3),repeat=3):
        for s in range(2,21,2):
            w=[base**x for x in [-3,0,1]]
            h=w[i]/w[j]; a=w[j]/w[k]; b=w[i]/w[k]
            assert a*h==b
            assert w[k]**s==(a**(-s//2))*(w[j]*w[k])**(s//2)
            for cutoff in range(1,5):
                if a<base**(-4*cutoff) and base**(-2*cutoff)<=b<=base**(2*cutoff):
                    assert h>base**(2*cutoff)
                if b<base**(-4*cutoff) and base**(-2*cutoff)<=a<=base**(2*cutoff):
                    assert h<base**(-2*cutoff)
                more+=2
            more+=2
print(f"{more} exact one-sided collar multiplier and orientation checks")
