from fractions import Fraction as F
from itertools import product
from math import factorial
r=F(11,2)
Zlow=sum((r*r/4)**k/F(factorial(k)*factorial(k+1)) for k in range(6))
assert 2*(F(1,3)+F(1,81))>F(11,16)
cap=F(65537,512)/(1152*Zlow)
assert 0<cap<F(1,125)
S=list(product(range(6),repeat=4)); a=(0,0,0,0)
def step(x,j,d=1):return tuple((v+(d if i==j else 0))%6 for i,v in enumerate(x))
star={(a,j) for j in range(4)}|{(step(a,j,-1),j) for j in range(4)}
def edges(x,j,k):return ((x,j),(step(x,j),k),(step(x,k),j),(x,k))
P=[edges(x,j,k) for x in S for j in range(4) for k in range(j+1,4)]
hits=[sum(e in star for e in p) for p in P]
assert len(star)==8 and hits.count(2)==24 and hits.count(0)==len(P)-24
defect=((1,0,0,0),1)
nonflat=[p for p in P if defect in p]
assert len(nonflat)==6 and all(p.count(defect)==1 for p in nonflat)
e=F(1,128); q=((1-e*e)/(1+e*e),2*e/(1+e*e))
assert sum(k*k for k in q)==1 and abs(q[0])<1
print("PASS native fine star and nonflat plaquettes, exact cap upper", float(cap))

