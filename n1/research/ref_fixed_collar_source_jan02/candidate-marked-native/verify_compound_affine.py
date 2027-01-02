"""Rational check of actual mean + d fixRoot on affine paths.
Checks the linear predictor identity, not nonlinear SU2 or selected integration.
"""
from fractions import Fraction as F
from itertools import product, permutations
from random import Random
rng=Random(1127)
def vecadd(x,y): return tuple(a+b for a,b in zip(x,y))
def path(x,a,b,order,A,B):
    x=list(vecadd(x,a)); s=F(0)
    for i in order:
        for _ in range(abs(b[i]-a[i])):
            if b[i]>a[i]:
                s+=sum(A[i][j]*x[j] for j in range(4))+B[i]
                x[i]+=1
            else:
                x[i]-=1
                s-=sum(A[i][j]*x[j] for j in range(4))+B[i]
    return s
def test(L):
    pts=list(product((-1,0,1),repeat=4))
    pts=[(0,0,0,0)]+rng.sample([p for p in pts if p!=(0,0,0,0)],6)
    weights=list(map(F,[rng.randrange(1,7) for _ in pts])); tot=sum(weights); weights=[w/tot for w in weights]
    mu=tuple(sum(w*a[j] for w,a in zip(weights,pts)) for j in range(4))
    A=[[F(rng.randrange(-3,4),3) for j in range(4)] for i in range(4)]
    W=[F(rng.randrange(-5,6),2) for i in range(4)]
    B=[W[i]/L-sum((A[i][j]-A[j][i])*mu[j] for j in range(4))-A[i][i]*F(L-1,2) for i in range(4)]
    orders=list(permutations(range(4)))
    def tau(x,a):
        base=tuple(L*v for v in x)
        return -sum(path(base,a,b,o,A,B) for b in pts for o in orders)/len(pts)/len(orders)
    def fix(x):
        return tau(x,(0,0,0,0))-sum(w*tau(x,a) for a,w in zip(pts,weights))
    def mean(x,i):
        return sum(w*path(tuple(L*v for v in x),a,tuple(v+(L if j==i else 0) for j,v in enumerate(a)),range(4),A,B) for a,w in zip(pts,weights))
    for x in [(0,0,0,0),(-1,2,3,-2)]:
        for i in range(4):
            xp=tuple(v+(j==i) for j,v in enumerate(x))
            actual=mean(x,i)+fix(xp)-fix(x)
            assert actual==L*L*sum(A[i][j]*x[j] for j in range(4))+W[i]
    return 8
n=sum(test(L) for L in [3,5,7] for _ in range(4))
print(f"PASS {n} exact rational affine mean + root gradient identities")
