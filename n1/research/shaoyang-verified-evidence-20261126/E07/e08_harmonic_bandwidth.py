"""Exact rank/degree checks and conservative Wilson plaquette truncation."""
from itertools import combinations
from fractions import Fraction as F
from math import factorial
weights=(-1,-1,0,0,1,1)
profiles=[max(sum(c) for c in combinations(weights,n)) for n in range(7)]
assert profiles==[0,1,2,2,2,1,0]
# Verify exact Stage30 C/P orientation identity on each spatial spin plane.
import sympy as s
p=s.Matrix([[0,1],[1,0]]); q=s.Matrix([[0,-s.I],[s.I,0]]); r=s.diag(1,-1)
gamma=[s.kronecker_product(p,a) for a in (p,q,r)]+[s.kronecker_product(q,s.eye(2))]
C=gamma[0]*gamma[2]
for g in gamma[1:]:
 Pp=(s.eye(4)+g)/2; Pm=(s.eye(4)-g)/2
 assert (C*Pp).T==-C*Pm and (C*Pm).rank()==2
assert max(profiles)==2
# Proof-bound Poisson upper tail: drop exp(-Lambda) and dominate the factorial tail geometrically.
def tail(M,L):
 if M+2<=L:return None
 return L**(M+1)/factorial(M+1)/(1-L/F(M+2))
for beta in (4,16,100):
 for M in range(1,3000):
  e=tail(M,F(2*beta))
  if e is not None and 81*e<F(1,10**6):break
 print('beta',beta,'M',M,'81*tail <=',float(81*e),'OT band',2+2*M,'A3 band',(7+4*M)/2)
print('oriented exterior maximal spins by occupation degree:',profiles)
