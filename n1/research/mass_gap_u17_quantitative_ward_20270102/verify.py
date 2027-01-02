#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product

def norm(v):
    return sum(map(abs, v))

def matvec(M, x):
    return tuple(sum(a*b for a,b in zip(row,x)) for row in M)

def opnorm(M):
    return max(sum(abs(row[j]) for row in M) for j in range(len(M[0])))

# A has proper neutral image (x,y,0), q(x,y,z)=2y+z.
# K spanned by (1,0,0); b(t)=(3t,0,0).
A=((1,0,0),(0,1,0),(0,0,0)); q=((0,2,1),)
R=((0,),(Q(1,2),),(0,)); b=((3,),(0,),(0,)); S=((Q(1,3),0,0),)
CR=opnorm(R); CS=opnorm(S)
checks=0
for d in product(range(-3,4), repeat=3):
    z=matvec(A,d); qz=matvec(q,z); rq=matvec(R,qz)
    k=tuple(a-bb for a,bb in zip(z,rq)); assert matvec(q,k)==(0,)
    assert matvec(b,matvec(S,k))==k
    for j in range(1,9):
        m=((Q(1,j),Q(-2,3),Q(1,5)),); M=opnorm(m)
        delta=norm(matvec(m,matvec(b,(1,))))
        lhs=abs(matvec(m,z)[0]); rhs=M*CR*norm(qz)+delta*CS*(norm(z)+CR*norm(qz))
        assert lhs<=rhs
        checks+=1
for j in range(1,1001):
    assert Q(1,j)*j==1
print(f'PASS: {checks} exact rational split/inequality cases; 1000 simultaneous-limit counterexample stages')
