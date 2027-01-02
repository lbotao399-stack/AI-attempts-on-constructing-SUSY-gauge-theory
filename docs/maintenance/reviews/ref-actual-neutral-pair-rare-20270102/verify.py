from itertools import product
from random import Random
import sympy as s
I=s.I
J=s.Matrix([[0,1],[-1,0]])
r=Random(19)
count=0
def pf4(A): return s.expand(A[0,1]*A[2,3]-A[0,2]*A[1,3]+A[0,3]*A[1,2])
for sj,sk in [(1,-1),(-1,1),(1,1),(-1,-1)]:
  C=s.diag(sj*J,sk*J);R=s.diag(J,J)
  for i in range(100):
    u=s.Rational(r.randrange(-5,6),3)+I*s.Rational(r.randrange(-5,6),7)
    v=s.Rational(r.randrange(-5,6),5)+I*s.Rational(r.randrange(-5,6),4)
    a=s.Rational(r.randrange(0,8),3);b=s.Rational(r.randrange(0,8),4)
    X=s.Matrix([[u,v],[-s.conjugate(v),s.conjugate(u)]])
    G=(a*s.eye(2)).row_join(X).col_join((sj*sk*X.H).row_join(b*s.eye(2)))
    assert G.T*C==C*G and R*G.conjugate()==G*R
    cov=G*C
    assert cov.T==-cov
    n=s.expand(u*s.conjugate(u)+v*s.conjugate(v))
    assert s.expand(sj*sk*pf4(cov))==a*b-sj*sk*n
    for x in range(2):
      assert s.expand(sum(cov[x,y]*s.conjugate(cov[x,y]) for y in [2,3]))==n
    count+=1
# Opposite-chirality Cayley G inverse: a=b=1 and off-diagonal quaternion.
C=s.diag(J,-J); R=s.diag(J,J)
def p(A): return pf4(C*A)/pf4(C)
P=s.diag(1,1,0,0);Q=s.diag(0,0,1,1)
for a,b in product(range(-2,3),repeat=2):
    X=s.Matrix([[s.Rational(a,3),I*s.Rational(b,5)],[I*s.Rational(b,5),s.Rational(a,3)]])
    G=s.eye(2).row_join(X).col_join((-X.H).row_join(s.eye(2)))
    D=G.inv()
    assert (2*D-s.eye(4)).H*(2*D-s.eye(4))==s.eye(4)
    for A in [D,D+s.eye(4)/5,s.zeros(4),s.zeros(4)+s.eye(4)/7]:
      pp=p(A); pj=p(A+P)-pp; pk=p(A+Q)-pp
      pjk=p(A+P+Q)-p(A+P)-p(A+Q)+pp
      # M_0q = signed complementary two-letter coefficient; only |.|² used.
      mu=[]
      for q in [2,3]:
        other=[i for i in range(4) if i not in [0,q]]
        x=(C*A)[other[0],other[1]]/pf4(C)
        mu.append(s.expand(x*s.conjugate(x)))
      assert s.expand(pp*pjk-pj*pk-sum(mu))==0
      if A==D: assert pj==pp and pk==pp
      count+=1
print(f"PASS {count} exact quaternion sign and full/minor polynomial identities")
