from itertools import product
from fractions import Fraction
from math import factorial, prod
# Native coordinates -> cut chart -> odd hard parent -> native cut
# -> ordinary centered parent. Include every raw coordinate,
# and both raw endpoint sites for each stored hard half.
def hard(x,N): return ((x+2*N-1)//2)%N
def parent(raw,N,L,cF,cN):
    m=N//L
    return (((hard((raw+cF)%(2*N),N)-cN)%N+(L-1)//2)//L)%m
checks=0
for N,L in [(6,3),(9,3),(15,5)]:
    for cF,cN,x in product(range(2*N),range(N),range(2*N)):
        raw0=(2*x+1-cF)%(2*N)
        z=x%N
        expected=(((z-cN)%N+(L-1)//2)//L)%(N//L)
        assert parent(raw0,N,L,cF,cN)==expected
        # Each physical raw frame key retains its native vertex;
        # even raw sites are NOT duplicated MID draws.
        assert hard((raw0+cF)%(2*N),N)==hard((raw0+1+cF)%(2*N),N)
        checks+=2
# Each original label shares own structural root. Added path and
# reference-query vertices merge components, never split copies.
for mvals in product(range(6),repeat=4):
    keys=[(e,i) for e,m in enumerate(mvals) for i in range(m)]
    # Merge arbitrary labels via extra owner joins.
    for owner in product(range(3),repeat=4):
        alpha=Fraction(1)
        for c in range(3):
            for e,m in enumerate(mvals):
                count=sum(e==e1 and owner[e1]==c for e1,i in keys)
                alpha/=factorial(count)
        assert alpha==prod(Fraction(1,factorial(m)) for m in mvals)
        checks+=1
# Finite probability outer product uses one probability law each
# for two lattices; local factors may share arbitrary paired reads.
f=[Fraction(1,3),Fraction(2,3)]
g=[Fraction(1,5),Fraction(3,10),Fraction(1,2)]
for a,b,c,d in product(range(-2,3),repeat=4):
    left=sum(f[i]*g[j]*(a+b*i)*(c+d*j) for i in range(2) for j in range(3))
    right=sum(f[i]*(a+b*i) for i in range(2))*sum(g[j]*(c+d*j) for j in range(3))
    assert left==right
    checks+=1
print('PASS',checks,'exact native-coordinate/divisor/probability diagnostics')
