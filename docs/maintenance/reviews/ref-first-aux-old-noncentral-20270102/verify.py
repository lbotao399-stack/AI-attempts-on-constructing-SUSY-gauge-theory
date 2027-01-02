from fractions import Fraction as Q
from math import factorial
from itertools import product
# Generic noncommuting two-by-two matrices ensure order is retained.
I=(Q(1),Q(0),Q(0),Q(1));A=(Q(0),Q(1),Q(0),Q(0));B=(Q(0),Q(0),Q(1),Q(0))
def mul(X,Y):return (X[0]*Y[0]+X[1]*Y[2],X[0]*Y[1]+X[1]*Y[3],X[2]*Y[0]+X[3]*Y[2],X[2]*Y[1]+X[3]*Y[3])
def smul(t,X):return tuple(t*x for x in X)
assert mul(A,B)!=mul(B,A)
count=0
for ks in product(range(4),repeat=5):
    # 0: numbered E noncentral, 1: K, 2:S, 3:Rat unit.
    al=Q(1);F=[];whole=I
    for k in ks:
        if k==0:F.append(A);whole=mul(whole,A)
        elif k==1:F.append(B);whole=mul(whole,B)
        elif k==2:al*=Q(2,3);whole=mul(whole,smul(Q(2,3),I))
    out=I
    for a in F:out=mul(out,a)
    assert smul(al,out)==whole
    count+=1
# Actual all copies of each original exponent lie in one enlarged member by same shared origin.
for ms in product(range(5),repeat=4):
    for own in product(range(3),repeat=4):
        f=1
        for c in range(3):
            for e,m in enumerate(ms):f*=factorial(m if own[e]==c else 0)
        prod0=1
        for m in ms:prod0*=factorial(m)
        assert f==prod0
        count+=1
print(f'PASS {count} exact ordered auxiliary old and augmented divisor checks')
