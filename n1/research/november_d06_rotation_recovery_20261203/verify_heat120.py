"""Finite algebra/constant checks only, not a Wilson continuum simulation."""
from itertools import product
from math import factorial, comb
from fractions import Fraction as F
# +/- 1,i,j,k, with 1-indexed signed coding.
Q=(1,2,3,4,-1,-2,-3,-4)
def mul(a,b):
    sg=(1 if a*b>0 else -1); a,b=abs(a),abs(b)
    if a==1: return sg*b
    if b==1: return sg*a
    if a==b: return -sg
    return sg*(9-a-b)*(1 if (a,b) in [(2,3),(3,4),(4,2)] else -1)
def inv(a): return a if abs(a)==1 else -a
def T(g,v): return [v[Q.index(mul(inv(g),x))] for x in Q]
def minus(x,y): return [a-b for a,b in zip(x,y)]
def mat(A,B): return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
I=[[int(i==j) for j in range(8)] for i in range(8)]
# An ACTUAL subgroup of SU(2); this atomic class measure is a finite fixture
# for the algebra, NOT the original Wilson angular Lévy measure.
weights={2:1,-2:1,3:2,-3:2,4:3,-4:3}
Fmat=[[sum(w*(I[i][j]-T(g,[row[j] for row in I])[i])
           for g,w in weights.items()) for j in range(8)] for i in range(8)]
count=0
for coeff in ([1,2,-3,5,1,-1,4,0],[0,1,-1,0,2,-3,0,4],[1]*8):
    A=[[I[i][j]*coeff[i] for j in range(8)] for i in range(8)]
    for n in range(5):
        B=[[0]*8 for _ in Q]
        for word in product(weights,repeat=n):
            c=list(coeff); w=1; G=1
            for h in word:
                c=minus(c,T(h,c)); w*=weights[h]; G=mul(h,G)
            for i,x in enumerate(Q): B[i][Q.index(mul(inv(G),x))]+=w*c[i]
        assert A==B
        C,D=mat(Fmat,A),mat(A,Fmat)
        A=[minus(c,d) for c,d in zip(C,D)]; count+=64
# Average of paired odd prefactor times analytic derivative recovers
# exactly the coefficient in the full sign-averaged original integrand.
pairs=0
for n in range(1,5):
    for deg in product(range(4),repeat=n):
        def value(s): 
            m=1
            for si,k in zip(s,deg):m*=si**(k+1)
            return m
        lhs=F(sum(value(signs) for signs in product((-1,1),repeat=n)),2**n)
        rhs=F(1)
        for k in deg:rhs*=F(1-(-1)**k,2)
        assert lhs==rhs
        pairs+=1
# Exact multinomial price collapse for allocations of repeated increments.
multi=0
for d in product(range(4),repeat=3):
    for n in range(9):
        terms=sum(F(d[0]**k*d[1]**j*d[2]**(n-j-k),
                    factorial(k)*factorial(j)*factorial(n-k-j))
                  for k in range(n+1) for j in range(n-k+1))
        assert terms==F(sum(d)**n,factorial(n)); multi+=1
# Native p(j,d) shift and composition checks for the doubled-circle estimate.
def p(j,d):return 4*j*d+2*d*d+3*d
bud=0
for j2 in range(30):
  j=F(j2,2)
  for a in range(5):
    for b in range(5):
      for t in [F(1,2),F(3,2),F(5,2)]:
        assert t*p(j+b,a)+F(1,2)*p(j,b)<=F(5,2)*p(j,a+b)
        bud+=1
print('Passed:',count,'ordered nonabelian finite subgroup matrix entries;',pairs,'paired multiaxis monomials;',multi,'exact multiplicity allocations;',bud,'two-half marked spin-circle budgets.')
