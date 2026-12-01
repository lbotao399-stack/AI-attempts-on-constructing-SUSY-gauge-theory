"""Exact algebra for recursive rotation alignment and composed calendar constants."""
from itertools import product, permutations
from fractions import Fraction as F
from math import prod

I=((F(1),F(0),F(0)),(F(0),F(1),F(0)),(F(0),F(0),F(1)))
def add(A,B):return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def scale(A,s):return tuple(tuple(s*x for x in a) for a in A)
def tr(A):return sum(A[i][i] for i in range(3))
def mul(A,B):return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
def det(A):
    a,b,c=A[0];d,e,f=A[1];g,h,i=A[2]
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
G=[]
for perm in permutations(range(3)):
    for s in product((-1,1),repeat=3):
        R=tuple(tuple(F(s[i] if j==perm[i] else 0) for j in range(3)) for i in range(3))
        if det(R)==1:G.append(R)
assert len(G)==24
B=[scale(I,F(0)),I,scale(I,F(-1,3))]
for i in range(9):B.append(scale(add(add(G[i],G[(i+7)%24]),G[(3*i+5)%24]),F(1,3)))
def child(B0):
    return [add(I,mul(B0,R)) for R in G]
# For each nonzero convex average, a depth-one child has nonconstant det
# over the cube rotation family, and an invertible member.
children=0
for C in B:
    S=child(C);vals=[det(x) for x in S]
    assert any(v!=0 for v in vals)
    if C!=B[0]:assert len(set(vals))>1
    else:assert S==[I]*24
    children+=1

# Generic held child matrices: exact conditional determinant identity for
# C0 + B1 R C1 S1 + B2 R' C2 S2, no root-background positivity assumed.
averages=0
for i in range(len(B)):
    C0=next(C for C in child(B[i]) if det(C))
    C1=next(C for C in child(B[(i+1)%len(B)]) if det(C))
    C2=next(C for C in reversed(child(B[(i+2)%len(B)])) if det(C))
    B1,B2=B[(i+3)%len(B)],B[(i+5)%len(B)]
    S1,S2=G[(2*i+1)%24],G[(5*i+3)%24]
    for R in G:
        A=add(C0,mul(mul(mul(B1,R),C1),S1))
        vals=[det(add(A,mul(mul(mul(B2,Rp),C2),S2))) for Rp in G]
        assert sum(vals)/24==det(A)+det(mul(mul(B2,C2),S2))
        averages+=1

# Small branching exact recursive witnesses. This fixture is algebraic,
# the theorem itself uses all original branching and compactness.
nested=0
for i in range(len(B)):
    roots=child(B[i]);others=child(B[(i+1)%len(B)])
    vals=[]
    B1=B[(i+2)%len(B)]
    for C0,C1,R in product(roots[::6],others[::6],G):
        vals.append(det(add(C0,mul(mul(mul(B1,R),C1),G[(i+2)%24]))))
    assert any(vals);nested+=1

calendar=0
for js in [(1,),(2,),(1,1),(3,1),(1,2,3),(2,1,2),(3,3,1)]:
    Ls=[3**j for j in js]
    R=prod(Ls);Ri=1
    a2=F(Ls[0]**3);branches=1;Ri=Ls[0]
    for L in Ls[1:]:
        a2/=L**5;branches*=L**4;Ri*=L
        assert a2*branches**2==Ri**3
    R0=1;k=0
    for i,L in enumerate(Ls):
        R0*=L
        if i<len(Ls)-1:k+=(R//R0)**4-(R//(R0*Ls[i+1]))**4
    assert k==(R//Ls[0])**4-1
    calendar+=1
energy=0
for ny,nw,cross in product(range(10),repeat=3):
    if cross>=nw:
        assert ny-2*cross+nw<=ny;energy+=1
print(f"PASS {children} child families + {averages} generic determinant conditional averages + {nested} nested witnesses + {calendar} composed calendar weights + {energy} Schur scalar controls")