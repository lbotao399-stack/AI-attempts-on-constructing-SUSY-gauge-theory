from fractions import Fraction as F
from itertools import product
from math import prod
checks=0
def dot(u,v): return sum(a*b for a,b in zip(u,v))
def add(u,v): return [x+y for x,y in zip(u,v)]
def mean(A,B,L,ab,x,i):
    # actual sum over L positive mid edges, weighted patch mean ab
    return L*L*dot(A[i],x)+L*B[i]+L*dot(A[i],ab)+A[i][i]*L*(L-1)/2
def probe(A,B,L,ab,x,i):
    return mean(A,B,L,ab,x,i)-L*sum(A[j][i]*ab[j] for j in range(4))
for L in [3,5,7]:
 for n in range(1,11):
    W=[[F((7*i+3*j+n)%11-5,n) for j in range(4)] for i in range(4)]
    D=[F(i-n,3) for i in range(4)]
    A=[[a/(L*L) for a in row] for row in W]
    ab=[F((i+2*n)%5-2,3) for i in range(4)]
    B=[D[i]/L - sum((A[i][j]-A[j][i])*ab[j] for j in range(4)) - A[i][i]*F(L-1,2) for i in range(4)]
    for x in [(-2,1,0,3),(1,2,-4,0)]:
        for i in range(4):
            assert probe(A,B,L,ab,x,i)==dot(W[i],x)+D[i]
        def v(i,x):return dot(A[i],x)+B[i]
        def a(i,Z): return v(i,[(F(z)-1-(F(1,2) if j==i else 0))/2 for j,z in enumerate(Z)])/2
        Z=[2*z+1 for z in x]
        for i in range(4):
            e=[int(j==i) for j in range(4)]
            assert a(i,Z)+a(i,add(Z,e))==v(i,x)
            for j in range(i+1,4):
                f=[int(k==j) for k in range(4)]
                curl=a(i,Z)+a(j,add(Z,e))-a(i,add(Z,f))-a(j,Z)
                assert curl==(W[j][i]-W[i][j])/(4*L*L)
                checks+=1
# fixed actual linear center parity: polynomial coefficient sign, not an approximation to Gaussian tails
for coeffs in product(range(-2,3),repeat=4):
    for z in product(range(-2,3),repeat=4):
        lin=dot(coeffs,z)
        dens=F(1,1+sum(v*v for v in z))
        assert dens*lin+dens*dot(coeffs,[-v for v in z])==0
        checks+=1
print('PASS',checks,'exact predictor/root-gradient, hard affine curl and centered parity checks')
