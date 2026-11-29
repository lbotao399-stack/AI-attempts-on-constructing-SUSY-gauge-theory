from itertools import combinations
from random import Random
from sympy import Matrix, eye, ones
I=eye(3)
T=[Matrix([[1,0,0],[0,0,-1],[0,1,0]]),
   Matrix([[0,0,1],[0,1,0],[-1,0,0]]),
   Matrix([[0,-1,0],[1,0,0],[0,0,1]]), I]
G=I*0
Cs=[]
for A,B in combinations(T,2):
 C=A*B*A.T*B.T
 Cs.append(C)
 assert C*C.T==I and C.det()==1
 G+=(I-C).T*(I-C)
assert G==5*I+ones(3) and G.eigenvals()=={8:1,5:2}
rng=Random(521)
for _ in range(64):
 v=Matrix([rng.randint(-30,30) for _ in range(3)])
 norm=lambda w:w.dot(w)
 E=sum(norm((I-A)*v) for A in T)/2
 assert E>=sum(norm((I-C)*v) for C in Cs)/48
assert 6*2592>=123**2 and 6*2592<126**2
print('6 exact plaquette blocks (Gram eigenvalues 5,5,8), 64 rational field checks, fixed-cap winding screen impossible from N=126')
