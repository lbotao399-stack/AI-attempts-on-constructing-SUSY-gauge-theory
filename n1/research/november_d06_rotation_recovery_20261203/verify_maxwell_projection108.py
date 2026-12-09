"""Independent integer checks for the first b=3 averaged compact gauge kernel.
No external libraries, floating comparisons, Monte Carlo or continuum input.
"""
from collections import Counter
from itertools import product, combinations
from math import comb
from fractions import Fraction as Q

Z=(0,0,0,0)
def move(x,i,d):
    p=list(x); p[i]+=d; return tuple(p)
def add(x,r): return tuple(a+b for a,b in zip(x,r))
def line(x,i,n): return [(move(x,i,k),i) for k in range(n)]
def tau(x,r):
    E=Counter()
    for i,n in enumerate(r):
        E.update(line(x,i,n)); x=move(x,i,n)
    return E
def edge(x,i,r):
    E=tau(x,r); E.update(line(add(x,r),i,3)); E.subtract(tau(move(x,i,3),r)); return E
def sq(x,i,j):
    return Counter({(x,i):1,(move(x,i,1),j):1,(move(x,j,1),i):-1,(x,j):-1})
def nz(x): return {k:v for k,v in x.items() if v}
M=256
def cert(i,j):
    S=Counter(); D=Counter()
    for r in product(range(3),repeat=4):
        E=edge(Z,i,r); E.update(edge(move(Z,i,3),j,r))
        E.subtract(edge(move(Z,j,3),i,r)); E.subtract(edge(Z,j,r))
        F=Counter()
        for u,v in product(range(3),repeat=2):
            p=move(move(r,i,u),j,v); S[p]+=1; F.update(sq(p,i,j))
        assert nz(F)==nz(E); D.update(E)
    assert sum(S.values())==81*9
    assert Q(sum(x*x for x in S.values()),81**2)==Q(361,729)
    assert Q(sum(x*x for x in D.values()),81**2)==Q(76,243)
for i,j in combinations(range(4),2): cert(i,j)
# y=2+2cos k, E[y^p]=binom(2p,p).  |S hat|^2=AABB/81^2,
# A=(y-1)^4, B=(y-1)^2. Difference walk v=1-Delta/16=sum(y)/16.
def one(p,d):
    return sum((-1)**(d-j)*comb(d,j)*comb(2*(p+j),p+j) for j in range(d+1))
def conv(t,u):
    return [sum(comb(n,j)*t[j]*u[n-j] for j in range(n+1)) for n in range(M+1)]
A=[one(j,4) for j in range(M+2)]
B=[one(j,2) for j in range(M+1)]
AB=conv(A,B)
C=conv(AB,AB)                                 # ∫ 81² |S hat|² (sum y)^n
D=conv(conv(A[1:],B),AB)                       # insert y_1
L=sum((Q(8*C[n]-2*D[n],81**2*16**(n+1)) for n in range(M)),Q())
U=L+Q(C[M],81**2*16**M)                        # 0<=projection symbol<=1
assert 0<L<U<Q(361,729)
print("six oriented planes, 486 individual offsets verified; ||S||²=361/729, ||d*S||²=76/243")
def outward(v,places,up):
    z=v*10**places
    return (z.numerator//z.denominator+int(up and z.denominator!=1))/10**places
print("fine projection per face lies in",outward(L,8,False),outward(U,8,True))
print("independent edge-noise fraction lies in",outward(4/(4+U),8,False),outward(4/(4+L),8,True))
