from itertools import combinations,product
import random
from fractions import Fraction as F
rng=random.Random(328)
# Exact exterior product in bitset order
def mul(A,B):
    C={}
    for i,a in A.items():
        for j,b in B.items():
            if i&j: continue
            parity=sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
            C[i|j]=C.get(i|j,F(0))+(-1)**parity*a*b
    return {i:c for i,c in C.items() if c}
def add(A,B):
    C=A.copy()
    for i,b in B.items(): C[i]=C.get(i,F(0))+b
    return {i:c for i,c in C.items() if c}
def scale(A,c):return {i:c*a for i,a in A.items() if c*a}
def exp(A,n):
    S={0:F(1)};T=S
    for k in range(1,n//2+1):
        T=scale(mul(T,A),F(1,k));S=add(S,T)
    return S
count=0
for n in (4,6,8):
 for _ in range(16):
    base={2**i+2**j:F(rng.randrange(-3,4)) for i,j in combinations(range(n),2)}
    sigmas=[];z=[]
    for k in range(n//2):
        u={1<<i:F(rng.randrange(-3,4)) for i in range(n)}
        v={1<<i:F(rng.randrange(-3,4)) for i in range(n)}
        sigma=mul(u,v);assert mul(sigma,sigma)=={}
        sigmas.append(sigma);z.append(F(rng.randint(1,4),rng.randint(1,4)))
    A=F(1)
    U=base
    for w,s in zip(z,sigmas):
        A*=1+w
        U=add(U,scale(s,w/(1+w)))
    expected=scale(exp(U,n),A)
    got={}
    for bits in product((0,1),repeat=len(z)):
        S=base.copy();w=F(1)
        for x,s,p in zip(bits,sigmas,z):
            if x:S=add(S,s);w*=p
        got=add(got,scale(exp(S,n),w))
    assert got==expected
    # all source test masks, including odd and repeated collisions by exterior algebra
    for mask in range(1<<n):
        assert mul(got,{mask:1})==mul(expected,{mask:1});count+=1
print(count,'all-mask finite heat weighted Gaussian comparisons PASS (exact rational exterior algebra)')
