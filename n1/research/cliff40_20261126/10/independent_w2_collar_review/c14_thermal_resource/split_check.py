from fractions import Fraction as Q
from itertools import product
# #53 wilson_gauge.py: coefficient 1/2 * quaternion vector sum, and 3 time planes.
cross={1:((2,3,1),(3,2,-1)),2:((3,1,1),(1,3,-1)),3:((1,2,1),(2,1,-1))}
terms={(i,l,a,j,k):Q(s,2) for i,l,a in product(range(3),range(4),range(1,4))
       for j,k,s in ((0,a,1),(a,0,1),*cross[a])}
assert len(terms)==144 and sum(map(abs,terms.values()))==72
# Include exact quaternion multiplication on all pairs of signed basis unit quaternions.
unit=[tuple(Q(s) if z==j else Q(0) for z in range(4)) for j,s in product(range(4),(-1,1))]
for x,y in product(unit,repeat=2):
    v=[x[0]*y[a]+x[a]*y[0]+sum(s*x[i]*y[j] for i,j,s in cross[a]) for a in range(1,4)]
    a=x[0]*y[0]-sum(x[i]*y[i] for i in range(1,4))
    assert a*a+sum(t*t for t in v)==1
# Charged-copy contraction. e,o physical have eigenvalues 2,3; charged irrep has 4
# orthogonal coordinates, each eigenvalue M. Intertwiner weights 1/sqrt(4)=1/2.
# A color-covariant entry maps e -> charged even; odd entry maps charged even -> o.
N,p,q,d=4,1,1,4
assert p+q==N-2
Z=lambda n: 2**n+3**n
for M in (3,100):
    Y=sum(Q(1,2)*M*Q(1,2) for _ in range(d))
    X=3*Y
    exact=Q(X*2**p*3**q,Z(N))
    cap=Q(M*Z(N-1),Z(N))
    assert Y==M and X==3*M and exact<=cap
    print('charged',M,'physical 3','X norm',X,'trace',exact,'Holder cap',cap)
# Degenerate physical eigenvalues: both norm and Hölder bound are saturated with Y=M swap.
for M in (3,100):
    exact=Q(2*(3*M)*3**(N-2),2*3**N)
    cap=Q(M*(2*3**(N-1)),2*3**N)
    assert exact==cap==Q(M,3)
# A bounded `X = T Y` need not have a uniformly bounded `T A T` representation.
eps=Q(1,10**6)
relative=eps/(eps*eps)
assert eps<=1 and relative==10**6
print('144 coordinate monomials; l1=72; sharp Holder case passed; relative amplification',relative)

