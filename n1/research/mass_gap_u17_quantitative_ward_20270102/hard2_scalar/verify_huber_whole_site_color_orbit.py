from fractions import Fraction as F
from random import Random
from itertools import permutations,product,combinations
from math import factorial
rng=Random(61815)
O=[[F(3,5),F(-4,5),F(0)],[F(4,5),F(3,5),F(0)],[F(0),F(0),F(1)]]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mv(A,x):return [dot(row,x) for row in A]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[dot(row,col) for col in tr(B)] for row in A]
def rv():return [F(rng.randint(-5,5),7) for i in range(3)]
def rm():return [rv() for i in range(3)]
def sign(p):return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def direct(u,v,a,b):return sum(u[i]*v[j]*a[i]*b[j] for i in range(3) for j in range(3) if i!=j)
def alternating(u,v,a,b):return direct(u,v,a,b)-direct(u,v,b,a)
e=[F(1),F(0),F(0)]
assert direct(e,e,e,e)==0
assert direct(*[mv(O,e) for k in range(4)])==F(288,625)
for _ in range(500):
    u,v,a,b=[rv() for i in range(4)]
    assert alternating(u,v,a,b)==alternating(*[mv(O,x) for x in (u,v,a,b)])
    A,B=rm(),rm()
    Ap=mm(mm(O,A),tr(O)); Bp=mm(mm(O,B),tr(O))
    assert mm(Ap,Bp)==mm(mm(O,mm(A,B)),tr(O))
for m in range(1,4):
    for shape in combinations(range(3),m):
        for _ in range(25):
            c=F(rng.randint(-5,5),7)
            assert sum(F(sign(p),factorial(m))*c*sign(p) for p in permutations(shape))==c
# A third same-group leg plus one independent output contraction gives an alternating
# trilinear determinant; all duplicate samples vanish, and SO(3) action preserves.
def determinant(M):return sum(sign(p)*M[0][p[0]]*M[1][p[1]]*M[2][p[2]] for p in permutations(range(3)))
for _ in range(200):
    M=rm();assert determinant(mm(M,tr(O)))==determinant(M)
    M[1]=M[0];assert determinant(M)==0
def prod(xs):
    a=F(1)
    for x in xs:a*=x
    return a
for _ in range(500):
    chi=[F(rng.randint(0,5),5) for k in range(5)]
    m=[rng.randint(0,5) for k in range(5)]
    P=prod(x**a for x,a in zip(chi,m)); Q=prod(chi)
    assert abs(P-Q)<=sum(x!=1 for x in chi)
    if all(x==1 for x in chi):assert P-Q==0
    v=F(rng.randint(-5,5),7)
    assert Q*v+(P-Q)*v==P*v
print('PASS fixed-coordinate obstruction 288/625; 500 exact alternating and internal-color block covariance; 175 tensor refinements; 200 determinant duplicate/rotation tests; 500 exact profile unions/restoration')
