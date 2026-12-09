"""Exact finite regressions for an isolated Haar cylinder; no 4D simulation."""
from fractions import Fraction as F
from itertools import product
from math import factorial, comb, prod
from functools import lru_cache

# Q8 encoded ±1,±i,±j,±k as 0,4; 1,5; 2,6; 3,7.
G=range(8)
def mul(x,y):
    i,j=x%4,y%4
    s=((x//4)^(y//4)^(int(i==j and i!=0) or int((i,j) in ((2,1),(3,2),(1,3)))))
    return 4*s+(i^j)
def inv(x): return x^4 if x%4 else x
def word(seq):
    x=0
    for y in seq: x=mul(x,y)
    return x
W=(9,3,2,1,5,3,2,1)
assert sum(W)==26
def ch(j,x):
    if j==4: return (2,-2)[x//4] if not x%4 else 0
    return 1 if j==0 or x%4 in (0,j) else -1
lam=[sum(F(W[x]*ch(j,x),26*(1+(j==4))) for x in G) for j in range(5)]
def KC(a,b,m):
    return sum(lam[j]**m*ch(j,a)*ch(j,b) for j in range(5))
@lru_cache(None)
def joins(U,V):
    n=len(U)
    # Make the n actual joins explicit, do not assume independent face products.
    faces=[[[W[word((U[i],y,inv(V[i]),inv(x)))] for y in G] for x in G] for i in range(n)]
    raw=sum(prod(faces[i][g[i]][g[(i+1)%n]] for i in range(n)) for g in product(G,repeat=n))
    return F(raw,26**n)
def ring(x,n): return (0,)*(n-1)+(x,)
checks=0
for a,b,n in product(G,G,(3,4)):
    U,V=ring(a,n),ring(b,n)
    assert joins(U,V)==KC(a,b,n)
    checks+=1
for i in range(20):
    U=tuple((i*j+3*j*j)%8 for j in range(3))
    V=tuple((3*i+2*j+i*j)%8 for j in range(3))
    assert joins(U,V)==KC(word(U),word(V),3)
    checks+=1
# Integrate each actual tangential link of the intervening ring, not one independently per face.
middle=tuple(product(G,repeat=3))
for a,b in ((0,4),(1,2),(4,4),(3,0)):
    ua,vb=ring(a,3),ring(b,3)
    assert sum(joins(ua,c)*joins(c,vb) for c in middle)/8**3 == KC(a,b,6)
    checks+=1
# Moment/Beta vs Laurent coefficient of I_d: cancel common (beta/2)^d.
# J normalized t^(2k) moment (1/2)_k/(d+1)_k.
mom=0
for d,k in product(range(1,21),range(16)):
    moment=F(1)
    for h in range(k): moment *= F(2*h+1,2*(d+1+h))
    laur=F(1,4**k*factorial(k)*factorial(d+k))
    assert moment/F(factorial(2*k)*factorial(d))==laur
    mom+=1
# Lagrange pair minor, and upper bound by Euclidean feature differences,
# on rational SU(2) cosines including distinct thermal-like ones.
def chars(c,d=9):
    arr=[F(1),2*c]
    for k in range(2,d): arr.append(2*c*arr[-1]-arr[-2])
    return arr
gram=0
for x,y,s in product([F(1),F(99,100),F(7,10),F(0),F(-1),F(-1,2)],repeat=3):
    r=abs(s)/2
    X,Y=chars(x),chars(y)
    wt=[r**j for j in range(len(X))]
    aa=sum(w*u*u for w,u in zip(wt,X)); bb=sum(w*v*v for w,v in zip(wt,Y))
    ab=sum(w*u*v for w,u,v in zip(wt,X,Y))
    det=aa*bb-ab**2
    two=sum(wt[j]*wt[k]*(X[j]*Y[k]-X[k]*Y[j])**2 for j in range(9) for k in range(j))
    assert det==two and det>=r*(2*x-2*y)**2
    assert aa+bb-2*ab==sum(w*(u-v)**2 for w,u,v in zip(wt,X,Y))
    gram+=1
print(f"PASS isolated sewing: {checks} exact nonabelian ring integrations (4 double-layer, 512 middle-ring assignments each); {mom} radial/Laurent coefficients; {gram} exact character Gram expansions.")
