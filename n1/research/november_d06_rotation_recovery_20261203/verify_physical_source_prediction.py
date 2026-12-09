"""Exact rational RP-to-prediction and compensated-clock checks. Toy only."""
from fractions import Fraction as F
from itertools import product
from math import comb
tests=0
# Finite stationary two-state reversible thermal Markov rings. The entire positive half
# (not just a boundary label) is conditioned upon. Vertex insertion Q(x)=x, mean zero.
for N in (8,10):
 H=N//2
 for rho in (F(1,3), F(3,5)):
  def K(u,v): return (1+rho*u*v)/2
  def C(t): return (rho**t+rho**(N-t))/(1+rho**N)
  prob={}; moment={}
  bs=list(range(H-1))
  for xs in product((-1,1),repeat=N):
   w=F(1,1+rho**N)
   for i in range(N): w*=K(xs[i],xs[(i+1)%N])
   key=xs[1:H+1]; prob[key]=prob.get(key,0)+w
   for b in bs: moment[key,b]=moment.get((key,b),0)+w*xs[-b]
  assert sum(prob.values())==1
  for coeff in product((-1,0,1),repeat=len(bs)):
   lhs=sum(sum(coeff[b]*moment[key,b] for b in bs)**2 / w for key,w in prob.items())
   rhs=sum(coeff[i]*coeff[j]*C(1+i+j) for i in bs for j in bs)
   assert 0<=lhs<=rhs; tests+=1
  for b in bs:
   for d in range(1,3):
    for l in (1,2):
     if b+d*l>=H: continue
     co=[(-1)**(d-i)*comb(d,i) for i in range(d+1)]
     gram=sum(co[i]*co[j]*C(1+2*b+(i+j)*l) for i in range(d+1) for j in range(d+1))
     expected=(rho**(1+2*b)*(1-rho**l)**(2*d)+rho**(N-1-2*b)*(rho**(-l)-1)**(2*d))/(1+rho**N)
     assert gram==expected; tests+=1
print('PASS',tests,'exact predictor inequalities / forward-return differences; finite comparator only')
