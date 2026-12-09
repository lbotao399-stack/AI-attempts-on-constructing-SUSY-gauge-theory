"""Exact independent finite checks. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import prod
from collections import Counter
c=Counter()
def mat(f):return tuple(tuple(F(f(i,j)) for j in range(3)) for i in range(3))
def mm(a,b):return mat(lambda i,j:sum(a[i][k]*b[k][j] for k in range(3)))
def sub(a,b):return mat(lambda i,j:a[i][j]-b[i][j])
def tr(a):return sum(a[i][i] for i in range(3))
def mult(*f):
    a=I
    for b in f:a=mm(a,b)
    return a
I=mat(lambda i,j:int(i==j))
# Midpoint seam product: left, shared and right cut (bitwise OR at shared).
Kh=mat(lambda i,j:(i+1) if i==j else 0)
K=mm(Kh,Kh)
P=mat(lambda i,j:int(i==j and i!=1)); KP=mm(K,P)
C=mat(lambda i,j:(10+i) if i==j else 1)
X=mult(Kh,C,Kh)
assert mm(X,P)!=mm(P,X)
for center in (F(-2,3),F(0),F(1,5)):
    Bm=mat(lambda i,j:(2*(i==j)-i*j+1)-center*C[i][j])
    B=mult(Kh,Bm,Kh)
    BD=(B,mult(P,B,P))
    for N in range(4,10):
        U=mult(*([X]*(N-2)))
        def word(a,b):return tr(mult(BD[a],U,BD[b]))
        D=sub(*BD)
        assert tr(mult(D,U,D))==sum((-1)**(a+b)*word(a,b) for a,b in product(range(2),repeat=2))
        for a,b in product(range(2),repeat=2):
            factors=[Bm,(K,KP)[a],C]+[u for _ in range(N-3) for u in (K,C)]+[(K,KP)[b],Bm,(K,KP)[a|b]]
            assert word(a,b)==tr(mult(*factors))
            c["two_mark_three_seam_identities"]+=1
# Ratios and sharp denominator. Source frame in original eigenbasis; sqrt(lambda) rational.
lam=(F(1),F(4,9),F(1,49)); sq=(F(1),F(2,3),F(1,7))
v=(1,2,-2); P=mat(lambda i,j:(i==j)-F(v[i]*v[j],9))
for seed in range(1,7):
    A=mat(lambda i,j:((seed*i*j+i+j+seed**2)%7)-3)
    B=mat(lambda i,j:A[i][j]*sq[i]*sq[j]); Y=mult(P,B,P); D=sub(B,Y)
    for N in (6,10,12):
        Z=sum(x**N for x in lam)
        E=sum(lam[i]**(N-2)*D[j][i]**2 for i,j in product(range(3),repeat=2))/Z
        e=F(0)
        for i,j in product(range(3),repeat=2):
            p=lam[i]**N/Z; r=lam[j]/lam[i]
            at=Y[j][i]/(sq[i]*sq[j])
            assert p*r*(A[j][i]-at)**2==lam[i]**(N-2)*D[j][i]**2/Z
            if r<=1:e+=p*r*(A[j][i]-at)**2
            c["relative_normalization"]+=1
        assert e<=E
for N in [12,16,24,32]:
    a=F(1,N)
    for den in [7,17,31,63,127,2**30,2**100]:
        ks={1,2,den//2,den//2+1,den-1}
        for k in sorted(ks):
            r=F(k,den); s=(1-r)**2/r
            core=(1-r**N)*(1+r)*(1-r)/r
            Zs=(F(1),F(2),F(4))
            field=[a**-2*core/(s+a*a*z) for z in Zs]
            d1=(field[0]-field[1])/(Zs[0]-Zs[1]); d2=(field[1]-field[2])/(Zs[1]-Zs[2])
            h=(d1-d2)/(Zs[0]-Zs[2])
            assert h==a*a*core/prod(s+a*a*z for z in Zs)
            assert 0<h/r<= (128*a*a*r if r<=F(1,2) else 8*a**-4)
            c["exact_DD_and_two_tail_bounds"]+=1
print(dict(sorted(c.items())))
