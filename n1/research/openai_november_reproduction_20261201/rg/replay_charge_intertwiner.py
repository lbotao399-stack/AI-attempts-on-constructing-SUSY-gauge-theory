"""Exact dimension and Bessel series invoices for the local form obstruction."""
from fractions import Fraction as F
from math import factorial
from sympy.physics.wigner import clebsch_gordan
from sympy import Rational

count=0
for n in (2,3,4,7,10,20):
  for k in (1,2,3,4):
    if n<k: continue
    # labels n=2l, k=2J are twice the spins
    labels=range(n-k,n+k+1,2)
    weights=[F(j+1,(n+1)*(k+1)) for j in labels]
    assert sum(weights)==1 and weights[0]==F(n-k+1,(n+1)*(k+1))
    for r in range(20):
        def rising(m,r):
            return factorial(m+r)//factorial(m)
        assert rising(n+1-k,r)<=rising(n+1,r)
    count+=1
checks=0
for n,k in ((2,1),(3,2),(5,2)):
  L,J=Rational(n,2),Rational(k,2)
  for label in range(n-k,n+k+1,2):
    S=Rational(label,2)
    total=0
    for a in range(-n,n+1,2):
      for b in range(-k,k+1,2):
          if abs(a+b)<=label:
              total+=clebsch_gordan(L,J,S,Rational(a,2),Rational(b,2),Rational(a+b,2))**2
    assert total==label+1
    checks+=1
print(count, 'exact band/dimension/positive-series checks;',checks,'independent Clebsch–Gordan projection sums')
