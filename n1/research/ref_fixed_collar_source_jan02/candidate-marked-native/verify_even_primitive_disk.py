from fractions import Fraction as F
from itertools import product
from math import comb
# Exact polynomial coefficient model only: verifies full unnormalized rare
# integral split and derivative. It is NOT a physical native owner test.
count=0
def add(a,b): return [x+y for x,y in zip(a,b)]
def sub(a,b): return [x-y for x,y in zip(a,b)]
def sc(a,b): return [a*x for x in b]
def der(a): return [i*a[i] for i in range(1,len(a))]
for w1,w2 in product(range(1,5),repeat=2):
  for t in range(1,6):
    mu=[F(w1,w1+w2+t),F(w2,w1+w2+t),F(t,w1+w2+t)]
    vals=[[F((j+1)*(i+2)*(-1)**(i+j)) for i in range(5)] for j in range(3)]
    WF=[F(i-2) for i in range(5)]
    full=[F(0)]*5
    for j in range(3): full=add(full,sc(mu[j],sub(vals[j],WF)))
    good=add(sc(mu[0],sub(vals[0],WF)),sc(mu[1],sub(vals[1],WF)))
    rare=sub(sc(mu[2],vals[2]),sc(mu[2],WF))
    assert full==add(good,rare)
    assert der(full)==add(der(good),der(rare))
    count+=2
# Exact coefficient-even fee derivative test, to check parity, not physical cap.
for k in range(1,8):
  for u in [F(i,16) for i in range(-8,9)]:
    assert (2*k)*(-u)**(2*k-1)==-(2*k)*u**(2*k-1)
    # integral second derivative bound on half ball, radius=1, sup fee <=1
    assert abs(2*k*u**(2*k-1))<=16*abs(u)
    count+=2
# weighted strip row arithmetic.
for n in range(2,10):
  r=[F(2**i) for i in range(n+1)]
  d=[r[j+1]/(400*n) for j in range(n)]
  for i in range(1,n+1):
    assert sum(d[j]/r[i] for j in range(i))<=F(1,400)
    count+=1
print(f'PASS {count} exact rational split/parity/strip checks; diagnostic only')
