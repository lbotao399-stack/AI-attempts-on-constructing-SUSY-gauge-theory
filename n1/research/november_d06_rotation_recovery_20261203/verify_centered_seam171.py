#!/usr/bin/env python3
"""Exact finite hinge, Wilson hop rank, score expansion and seam checks."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def transpose(a):
    return list(map(list,zip(*a)))


def rank(a):
    a = [list(map(Q, r)) for r in a]
    dim = 0
    for j in range(len(a[0])):
        row = next((i for i in range(dim,len(a)) if a[i][j]),None)
        if row is None:
            continue
        a[dim],a[row] = a[row],a[dim]
        for i in range(dim+1,len(a)):
            c = a[i][j]/a[dim][j]
            if c:
                a[i] = [x-c*y for x,y in zip(a[i],a[dim])]
        dim+=1
    return dim


def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def rot(z):
    n = sum(x*x for x in z)
    w = (1-n)/(1+n)
    x,y,z = (2*x/(1+n) for x in z)
    return [[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],
            [2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],
            [2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]]


hinge=0
for x,t,j in product(range(-12,13),range(-12,13),range(13)):
    assert max(x,t+j)+max(x,t-j)-2*max(x,t)==max(0,j-abs(x-t))
    hinge+=1

links=0
R=[rot(t) for t in product((Q(-1,2),Q(0),Q(1,3)),repeat=3)]
for A,B in product(R,repeat=2):
    assert matmul(A,transpose(A))==[[int(i==j) for j in range(3)] for i in range(3)]
    F=[[x-y for x,y in zip(row,col)] for row,col in zip(A,B)]
    # A diagonal two-of-four spin projector exhibits its exact tensor rank.
    H=[[F[i%3][j%3] if i//3==j//3 and i//3<2 else 0
        for j in range(12)] for i in range(12)]
    assert rank(F)<=2 and rank(H)==2*rank(F)<=4
    links+=1

# Rational Chebyshev verification without irrational v=L*sinh(theta/2):
# v^2/L^2=(1-r)^2/(4r); v/sqrt(L^2+v^2)=(1-r)/(1+r).
scores=0
for r,y,D in product((Q(1,5),Q(1,2),Q(4,5),Q(23,24)),
                     [Q(i,12) for i in range(-12,13)],range(1,18)):
    t=(1-r)**2/(4*r)
    f=t/(t+(1-y)/2)
    g=(1-r)/(1+r)
    a,b=Q(1),y
    partial=Q(1)
    for j in range(1,D+1):
        partial+=2*r**j*b
        a,b=b,2*y*b-a
    assert abs(f-g*partial)<=2*g*r**(D+1)/(1-r)
    assert f==(1-r)**2/(1-2*r*y+r*r)
    scores+=1

# Literal flat Wilson AP/P and all-AP on 3^4; cosines are rational.
P=(Q(0),Q(3,2),Q(3,2))
AP=(Q(1,2),Q(2),Q(1,2))
def flat_squares(seams):
    return sorted(2*sum(x)+2*sum(x[i]*x[j] for i in range(4) for j in range(i+1,4))
                  for x in product(*seams))
th=flat_squares((AP,P,P,P))
aa=flat_squares((AP,)*4)
assert th[:3]==[1,1,4] and aa[0]==7
assert 6*sum(q<2 for q in th)==12 and 6*sum(q<2 for q in aa)==0

paths=0
for N in range(3,9):
    for steps in range(N):
        for word in product((-1,0,1),repeat=steps):
            for start in range(N):
                x,sign=start,1
                for d in word:
                    nxt=x+d
                    if nxt<0 or nxt>=N:
                        sign=-sign
                    x=nxt%N
                if x==start:
                    assert sign==1
                    paths+=1

angular=0
for f,g in product(product((-1,0,1),repeat=3),repeat=2):
    # Shift-randomized pair on the 3-cycle: exact translation invariant law.
    def mean(z):
        return Q(sum(z),len(z))
    w=(2,1,-3)
    lhs=sum(w[h]*(mean([f[x]*g[(x+h)%3] for x in range(3)])-mean(f)*mean(g))
            for h in range(3))
    rhs=mean([sum(w[h]*f[x]*g[(x+h)%3] for h in range(3)) for x in range(3)])
    assert lhs==rhs
    angular+=1

print(f"{hinge} symmetric hinge identities; {links} exact SO(3) tensor hop ranks")
print(f"{scores} rational spectral-score tail tests; {paths} closed seam signs")
print(f"162 flat Wilson momenta; AP/P versus all-AP pair count 12:0; {angular} zero-sum angular tests")

low=0
for q,n in product((Q(1,100), Q(1,11), Q(1,4)),range(1,7)):
    for a in product((Q(0),Q(1,3),Q(1,2)),repeat=n):
        b=[x+q for x in a]
        assert 0 <= prod(b)-prod(a) <= 4*q
        low+=1
print(f"{low} exact small-pair product bounds")
