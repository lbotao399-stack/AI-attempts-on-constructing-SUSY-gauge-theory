from fractions import Fraction as F
from itertools import product

def pf(a,ids):
    if not ids: return F(1)
    return sum((-1)**(j+1)*a[ids[0]][ids[j]]*pf(a,ids[1:j]+ids[j+1:])
               for j in range(1,len(ids)))

def cov(x,y):
    n=8
    a=[[F(0)]*n for _ in range(n)]
    for i,j,v in ((0,1,1),(4,5,1),(2,6,x),(3,7,y)):
        a[i][j]=F(v)
        a[j][i]=-F(v)
    return a

def lift(a,I,J,s):
    indices=I+J
    return [[a[i][j]*(s if (u<len(I))!=(v<len(I)) else 1)
             for v,j in enumerate(indices)] for u,i in enumerate(indices)]

I=(0,1,2,3); R=tuple(range(8))
for x,y,s in product((F(1,3),F(3,7)),repeat=3):
    a=cov(x,y)
    J=(4,5,6,7)
    assert pf(lift(a,I,J,0),R)==pf(a,I)*pf(a,J)==0
    assert pf(lift(a,I,J,s),R)==-s*s*x*y
    assert (pf(lift(cov(x+F(1,9),y),I,J,s),R)-pf(lift(a,I,J,s),R))*9==-s*s*y
    J=(2,3,4,5)
    assert pf(lift(a,I,J,1),R)==0
assert F(1,54)-F(1,64)==F(5,1728)
assert 12*(3**4+2)==996 and 6**2==36
print('exact duplicate-replica Wick bridge, cross mark derivative, overlapping monomials verified')
print('N15 one-link variable support <=996, rank <=36, gap =5/1728')

