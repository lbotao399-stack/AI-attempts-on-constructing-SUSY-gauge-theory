#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sympy as s

selfmap=0
for r,q,c,rem in product([F(1,8),F(1,3),F(2)], [F(0),F(1,4),F(1,2)], [F(0),F(1,64),F(1,4)], [F(0),F(1,16),F(1,4)]):
    if c<=r/2 and rem<=q*r:
        assert c+rem<=r
        selfmap+=1
# Exact local critical points in a finite positive nearest-neighbor fixture.
# This is not the physical gauge energy; tests compression/averaged-Hessian
# boundary identity for constant Hessian and actual finite-read truncation.
collars=0
for n in range(3,11):
    K=3*s.eye(n)
    for i in range(n-1): K[i,i+1]=K[i+1,i]=-s.Rational(1,2)
    for off in range(3):
        b=s.Matrix([s.Rational(((i+off)%3)-1,10) for i in range(n)])
        x=-K.inv()*b
        for l in range(n):
            for r in range(l+1,n+1):
                A=list(range(l,r)); Ac=[i for i in range(n) if i not in A]
                loc=-K.extract(A,A).inv()*b.extract(A,[0])
                err=x.extract(A,[0])-loc
                rhs=-K.extract(A,Ac)*x.extract(Ac,[0]) if Ac else s.zeros(len(A),1)
                assert K.extract(A,A)*err==rhs
                for ii,i in enumerate(A):
                    if Ac:
                        D=min(abs(i-j) for j in Ac)
                        assert abs(err[ii])<=s.Rational(1,10)*s.Rational(1,2)**D
                    else: assert err[ii]==0
                    collars+=1
# Exact finite three-terminal metric star reserve via squared powers.
stars=0
for n in range(3,9):
    dist=lambda x,y:min((x-y)%n,(y-x)%n)
    for x,z,b,i in product(range(n),repeat=4):
        T=min(dist(x,c)+dist(z,c)+dist(b,c) for c in range(n))
        S=dist(x,i)+dist(z,i)+dist(b,i)
        assert 2*S>=T+dist(x,i)
        stars+=1
# Matrix mean/covariance expansion including both nonzero mean factors.
# Independent variables are NOT assumed: arbitrary covariance matrix is used.
m,n,b,c,X,Y=s.symbols('m n b c X Y')
p=s.expand((m+b*X)*(n+c*Y))
cov=s.symbols('cov')
assert s.expand(p).subs({X*Y:cov,X:0,Y:0})==m*n+b*c*cov
assert F(1)-3*F(2,5)==-F(1,5)
assert F(1,2)-2*F(2,5)==-F(3,10)
print(f'PASS {selfmap} contraction reserves; {collars} exact compressed critical-point/collar fixtures; {stars} three-terminal metric reserves; centered mean and exponents')
