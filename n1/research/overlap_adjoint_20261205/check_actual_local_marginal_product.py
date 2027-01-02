from fractions import Fraction as F
from random import Random
r=Random(154879)
def det(a):
    a=[list(map(F,row)) for row in a]
    d=F(1)
    for i in range(len(a)):
        p=next((j for j in range(i,len(a)) if a[j][i]),None)
        if p is None:return F(0)
        if p!=i: a[i],a[p]=a[p],a[i]; d=-d
        q=a[i][i];d*=q
        for j in range(i+1,len(a)):
            f=a[j][i]/q
            for k in range(i,len(a)):a[j][k]-=f*a[i][k]
    return d
def inverse(a):
    n=len(a);a=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(a)]
    for i in range(n):
        p=next(j for j in range(i,n) if a[j][i]);a[i],a[p]=a[p],a[i]
        q=a[i][i];a[i]=[x/q for x in a[i]]
        for j in range(n):
            if j!=i:
                q=a[j][i];a[j]=[u-q*v for u,v in zip(a[j],a[i])]
    return [x[n:] for x in a]
def shuffle_sign(xs):
    return (-1)**sum(xs[i]>xs[j] for i in range(len(xs)) for j in range(i+1,len(xs)))
for _ in range(1500):
    sizes=[r.randrange(5) for j in range(r.randrange(1,6))]
    own=[c for c,n in enumerate(sizes) for _ in range(n)]
    n=len(own); perm=list(range(n));r.shuffle(perm);own=[own[i] for i in perm]
    M=[[F(r.randrange(-3,4)) if own[i]==own[j] else F(0) for j in range(n)] for i in range(n)]
    C=[[sum(M[i][k]*M[j][k] for k in range(n))+F(i==j) for j in range(n)] for i in range(n)]
    z=[F(r.randrange(-10,11),7) for i in range(n)]
    P=inverse(C);d=F(1);q=F(0);full=sum(z[i]*P[i][j]*z[j] for i in range(n) for j in range(n))
    for c in range(len(sizes)):
        a=[i for i in range(n) if own[i]==c]; B=[[C[i][j] for j in a] for i in a];Q=inverse(B)
        d*=det(Q);q+=sum(z[i]*Q[ii][jj]*z[j] for ii,i in enumerate(a) for jj,j in enumerate(a))
    assert d==det(P) and q==full
    A=[r.randrange(len(sizes)) for i in range(r.randrange(20))]
    C0=[c for c in range(len(sizes)) for i in range(2*r.randrange(5))];r.shuffle(C0)
    assert shuffle_sign(A+C0)==shuffle_sign(A)*shuffle_sign(C0)
print('PASS 1500 exact rational principal block determinant/quadratic and marked A/even C shuffle identities')
# Unowned postgraph extra operand witnesses nonzero cross covariance.
# A physical coordinate shared by both would be literally the same column.
C=[[F(2),F(1)],[F(1),F(2)]]
assert det(C)==3 and det(C)!=C[0][0]*C[1][1]
print('PASS explicit unowned-coordinate covariance counterexample')
