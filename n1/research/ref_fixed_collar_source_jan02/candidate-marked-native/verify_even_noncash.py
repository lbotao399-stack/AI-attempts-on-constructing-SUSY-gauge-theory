from itertools import product
from fractions import Fraction as Q
import numpy as np
rng=np.random.default_rng(204)
checks=0
# Real/Gaussian integer data with exact complex arithmetic for bounded small integers.
m=4; n=3
supports=(0,1,2,3)
for _ in range(16):
    X=rng.integers(-3,4,(m,m))+1j*rng.integers(-3,4,(m,m))
    K=X-X.T
    Ws=[rng.integers(-2,3,(m,n))+1j*rng.integers(-2,3,(m,n)) for _ in supports]
    for b in (False,True):
        for ride in supports:
            B=np.zeros((n,n),complex)
            for i,j in product(supports,repeat=2):
                if i|j!=ride: continue
                B+=Ws[i].conj().T@K@Ws[j].conj() if b else Ws[i].T@K@Ws[j]
            assert np.array_equal(B.T,-B); checks+=1
            for a,c in product(range(n),repeat=2):
                if a<c:
                    assert (B[a,c]-B[c,a])/2==B[a,c];checks+=1
                elif a==c:
                    assert B[a,c]==0;checks+=1
        A=sum(Ws)
        J=sum(Ws[:2])
        U=sum(Ws[2:])
        left=lambda W:W.conj().T if b else W.T
        right=lambda W:W.conj() if b else W
        f=lambda V,W:left(V)@K@right(W)
        assert np.array_equal(f(J,J)-f(A,A),-(f(U,J)+f(A,U))); checks+=1
# Exact per-label reallocation: subtract old, add new, force difference.
for m0,m1 in product((0,1),repeat=2):
    for g,u in product(range(-3,4),repeat=2):
        old=m0*g; new=m1*g; forced=old-new
        assert (m0*u-old)+new+forced==m0*u;checks+=1
# Owner union injection and mandatory left factor on arbitrary finite masks.
left=(0b0011,0b0110,0b1100)
for D in range(1,16):
    tup=tuple(D & x for x in left)
    assert tup[0]|tup[1]|tup[2]==D;checks+=1
    for E in range(1,16):
        if E!=D: assert tuple(E & x for x in left)!=tup;checks+=1
print(f"{checks} exact bounded-integer / rational identities PASS")
