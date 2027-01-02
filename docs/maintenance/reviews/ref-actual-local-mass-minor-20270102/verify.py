from itertools import combinations
from functools import lru_cache
from random import Random
import sympy as s

I=s.I
C0=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
R0=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
G=s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]])
C=s.diag(C0,C0); R=s.diag(R0,R0)
ident=s.eye(8)
pairs=[(0,1),(2,3),(4,5),(6,7)]
def pf(A):
    @lru_cache(None)
    def inner(ids):
        if not ids:return s.Integer(1)
        i=ids[0]
        return s.expand(sum((-1)**(j+1)*A[i,ids[j]]*inner(ids[1:j]+ids[j+1:])
                            for j in range(1,len(ids))))
    return inner(tuple(range(A.rows)))
Pc=pf(C)
def p(D): return pf(C*D)/Pc
def diag(ids): return s.diag(*[int(i in ids) for i in range(8)])
def square_abs(x): return s.expand(x*s.conjugate(x))
r=Random(724)
checks=0
for a in [s.Rational(0),s.Rational(1,2),s.Rational(-3,2),s.Rational(2)]:
    K=s.kronecker_product(s.Matrix([[0,a],[-a,0]]),G)
    D=(ident+K).inv()
    V=2*D-ident
    assert V.H*V==ident and D.T*C==C*D and R*D.conjugate()==D*R
    for A in [D, s.diag(s.zeros(4),s.eye(4))]:
      assert A.T*C==C*A and R*A.conjugate()==A*R
      assert (2*A-ident).H*(2*A-ident)==ident
      for j in range(4):
        assert p(A+diag(pairs[j]))==2*p(A)
      for size in [1,2,3,4]:
        for keep in combinations(range(4),size):
          S=sorted(i for j in keep for i in pairs[j])
          other=[i for i in range(8) if i not in S]
          coeff=pf((C*A).extract(other,other))/pf(C.extract(other,other))
          assert coeff.is_nonnegative
          # use arbitrary source pairings in S; all selected J blocks disjoint.
          r.shuffle(S); m=s.Rational(2,3)
          J=s.zeros(8)
          for x,y in zip(S[::2],S[1::2]):
            z=r.choice([m,-m,I*m,-I*m,0])
            J[x,y]=z;J[y,x]=-z
          rhs=p(A+m*diag(S))
          assert rhs.is_nonnegative
          assert square_abs(p(A+C.inv()*J))<=2**len(S)*rhs**2
          # Arbitrary deletion word coefficient, absolute independent of order.
          removed=S[:2]
          rest=[i for i in range(8) if i not in removed]
          coeff_abs2=square_abs(pf((C*A).extract(rest,rest))/Pc)
          assert coeff_abs2 <= 2**len(S)*m**(-2)*rhs**2
          checks+=1
print(f"PASS {checks} exact rational-complex local source/minor and paired compression tests")
