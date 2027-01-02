from fractions import Fraction as F
from itertools import product
from math import factorial
import random
rng=random.Random(20270102)
def pol(fun,args):
    d=len(args); dim=len(args[0]);s=F(0)
    for b in product([0,1],repeat=d):
        u=[sum(args[i][j] for i in range(d) if b[i]) for j in range(dim)]
        s+=(-1)**(d-sum(b))*fun(u)
    return s/factorial(d)
for _ in range(300):
    d=rng.choice([3,4]);dim=3
    c=[(rng.randrange(-4,5),[rng.randrange(dim) for j in range(d)]) for k in range(10)]
    def f(x):
        def m(a,i):
            r=a
            for j in i:r*=x[j]
            return r
        return sum(m(a,i) for a,i in c)
    X=[F(rng.randrange(-3,4)) for j in range(dim)]
    i,j= [rng.randrange(dim) for k in range(2)]
    ei=[F(int(k==i)) for k in range(dim)]; ej=[F(int(k==j)) for k in range(dim)]
    tw=F(0)
    for a,inds in c:
        for k in range(d):
            for l in range(d):
                if k==l or inds[k]!=i or inds[l]!=j:continue
                r=F(a)
                for h,idx in enumerate(inds):
                    if h!=k and h!=l:r*=X[idx]
                tw+=r
    assert tw==d*(d-1)*pol(f,[X]*(d-2)+[ei,ej])
def mul(A,B):return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)]for i in range(2)]
def tr(A):return A[0][0]+A[1][1]
for _ in range(500):
    a,b,d= [F(rng.randrange(1,8),3) for i in range(3)]
    A=[[a+b*b,b*d],[b*d,d*d+1]]
    H=[[[F(rng.randrange(-5,6),7) for j in range(2)] for i in range(2)] for k in range(2)]
    H1,H2=H
    for X in H:X[1][0]=X[0][1]
    D0=A[0][0]*A[1][1]-A[0][1]**2
    D1=A[0][0]*H1[1][1]+A[1][1]*H1[0][0]-2*A[0][1]*H1[0][1]
    D2=A[0][0]*H2[1][1]+A[1][1]*H2[0][0]+H1[0][0]*H1[1][1]-2*A[0][1]*H2[0][1]-H1[0][1]**2
    R=[[A[1][1]/D0,-A[0][1]/D0],[-A[0][1]/D0,A[0][0]/D0]]
    U=mul(R,H1)
    assert F(1,2)*tr(mul(R,H2))-F(1,4)*tr(mul(U,U))==F(1,2)*D2/D0-F(1,4)*(D1/D0)**2
print('PASS 300 exact finite cubic/quartic Hessian polarizations and 500 exact trace-log quadratic identities')
