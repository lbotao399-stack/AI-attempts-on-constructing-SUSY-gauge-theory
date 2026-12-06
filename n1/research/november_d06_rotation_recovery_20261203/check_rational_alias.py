from fractions import Fraction as Q
from itertools import product
from math import gcd
n=(1,1,1,5)
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
S=lambda x:(x[0],x[1],x[2],-x[3])
H=lambda x:tuple(Q(a)-Q(dot(n,x),14)*b for a,b in zip(x,n))
R=lambda x:S(H(x))
checks=0
assert dot(n,n)==28; checks+=1
assert 2*Q(25,28)-1==Q(11,14); checks+=1
for j in range(1,14):
    assert all((j*v)%14 for v in n)
    assert all((j*v)%14 for v in S(n)); checks+=8
for x in product(range(-5,6),repeat=4):
    y=H(x)
    assert all(t.denominator==1 for t in y)==(dot(x,n)%14==0); checks+=1
    assert H(y)==x and dot(y,y)==dot(x,x); checks+=2
    if dot(x,n)%14==0:
        ry=R(x)
        assert dot(S(ry),n)%14==0 and H(S(ry))==x; checks+=2
# Orthogonal character filter via exact coefficient counts in Z[z]/(z^14-1).
for residue in range(14):
    c=[0]*14
    for j in range(14): c[(residue*j)%14]+=1
    if residue==0: assert c[0]==14 and sum(c[1:])==0
    else:
        d=gcd(residue,14); assert c==[d if i%d==0 else 0 for i in range(14)]
    checks+=1
# Exact Lagrange tensor factor: basis reproduces each fixed monomial to degree p.
for p in range(1,7):
    for x in (Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)):
        L=[]
        for i in range(p+1):
            w=Q(1)
            for j in range(p+1):
                if j!=i: w*=Q(x-j,i-j)
            L.append(w)
        for d in range(p+1):
            assert sum(w*i**d for i,w in enumerate(L))==x**d; checks+=1
print(f"{checks} exact geometry, alias residue and interpolation controls passed")
