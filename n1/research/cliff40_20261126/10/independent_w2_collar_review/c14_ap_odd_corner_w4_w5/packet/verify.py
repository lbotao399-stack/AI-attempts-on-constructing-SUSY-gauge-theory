from fractions import Fraction as F
from itertools import product
T=((0,1,0),(0,0,1),(-1,0,0))
def solve(a,b):
    a=[[F(v) for v in row]+[F(w)] for row,w in zip(a,b)]
    for i in range(3):
        j=next(j for j in range(i,3) if a[j][i])
        a[i],a[j]=a[j],a[i]
        s=a[i][i];a[i]=[x/s for x in a[i]]
        for j in range(3):
            if i!=j:
                s=a[j][i];a[j]=[u-s*v for u,v in zip(a[j],a[i])]
    return [row[-1] for row in a]
for j,spin in product(range(-108,109),(0,1)):
    m=F(j,108**2)
    A=[[(1+m)*(i==k)-(T[k][i] if spin else T[i][k])+F(1,3) for k in range(3)] for i in range(3)]
    S=3-sum(solve(A,[1,1,1]))
    exact=F(1,3)+F(8,27)*(m+F(1,2))/(m*m+m+1)+F(1,27)/(m+2)
    assert S*exact==1 and S>F(1987,1000) and abs(exact-F(1,2))<=F(1,321)
t=[F(0)]
for n in range(8):
    t.append((int(n==0)-sum(t[k]*t[n-k] for k in range(n+1)))/F(2*(n+1)))
assert [-2*t[i] for i in (3,5,7)]==[F(1,12),F(-1,120),F(17,20160)]
assert F(8,27)*F(1,2)-F(1,108)==F(5,36)
assert -F(8,27)+F(1,216)==F(-7,24)
r=F(1,2**16)
assert r**5/(60*(9-r**2))<F(1,2**89)
print('434 exact native-Schur/alias pairs; W5 quadratic = -7/24, W4 = 0; strict inverse margin and cubic remainder checks pass')
