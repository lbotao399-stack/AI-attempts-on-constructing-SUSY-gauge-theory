from fractions import Fraction as F
from random import Random
from itertools import product,combinations,permutations
from math import factorial
rng=Random(111)
def sign(p):return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def umul(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            inv=sum(1 for u in range(6) for v in range(6) if i>>u&1 and j>>v&1 and u>v)
            out[i|j]=out.get(i|j,F(0))+(-1)**inv*x*y
    return {k:v for k,v in out.items() if v}
def add(a,b):
    z=a.copy()
    for i,x in b.items():z[i]=z.get(i,F(0))+x
    return {k:v for k,v in z.items() if v}
def scale(a,s):return {k:x*s for k,x in a.items() if x*s}
def det(B):
    n=len(B)
    return sum(sign(p)*prod(B[i][p[i]] for i in range(n)) for p in permutations(range(n)))
def prod(xs):
    x=F(1)
    for y in xs:x*=y
    return x
def rm():return [[F(rng.randint(-5,5),7) for j in range(3)] for i in range(3)]
def mm(A,B):return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def tr(A):return list(map(list,zip(*A)))
O=[[F(3,5),F(-4,5),F(0)],[F(4,5),F(3,5),F(0)],[F(0),F(0),F(1)]]
for _ in range(200):
    B=rm();h=F(rng.randrange(1,5)); B=[[h*h*v for v in row] for row in B]
    Q={(1<<a)|(1<<(3+b)):B[a][b] for a,b in product(range(3),repeat=2)}
    powQ={0:F(1)}; expQ={};prodQ={0:F(1)}
    for mask,c in Q.items():prodQ=umul(prodQ,{0:F(1),mask:c})
    S=sum(abs(v) for row in B for v in row)
    for m in range(5):
        term=scale(powQ,F(1,factorial(m)))
        minors={}
        for I in combinations(range(3),m):
            for J in combinations(range(3),m):
                mask=sum(1<<i for i in I)+sum(1<<(3+j) for j in J)
                c=(-1)**(m*(m-1)//2)*det([[B[i][j] for j in J] for i in I])
                if c:minors[mask]=c
        assert term==minors
        assert sum(abs(c) for c in term.values())<=S**m/factorial(m)
        expQ=add(expQ,term);powQ=umul(powQ,Q)
    assert expQ==prodQ
    transformed={}
    for mask,c in prodQ.items():
        w={0:c}
        for u in range(6):
            if mask>>u&1:
                m=u%3;off=0 if u<3 else 3
                w=umul(w,{1<<(off+i):O[i][m] for i in range(3)})
        transformed=add(transformed,w)
    C=mm(mm(O,B),tr(O));expected={0:F(1)}
    for a,b in product(range(3),repeat=2):
        expected=umul(expected,{0:F(1),(1<<a)|(1<<(3+b)):C[a][b]})
    assert transformed==expected
print('PASS 200 exact actual graph color blocks: nine-key product, original degree factorial, all minors, m>=4 zero, L1 magnitude, exterior SO3 covariance')
