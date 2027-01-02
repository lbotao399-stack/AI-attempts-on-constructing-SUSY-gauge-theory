import itertools
from fractions import Fraction as F
def mm(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def add(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def sc(c,A):return [[c*a for a in r] for r in A]
def tr(A):return [list(c) for c in zip(*A)]
P=[[1,0],[0,0]]
D=[[0,F(2,3)],[F(-3,7),0]]
l=F(1,5); L=3
n=0
# finite signed coefficient example of exact moment transfer, all full matrices arbitrary
for coeff in itertools.product(range(-2,3),repeat=4):
 K=[[coeff[0],coeff[1]],[coeff[2],coeff[3]]]
 x,y=-2,3; delta=1
 a0=sc(l,P); ax=add(D,sc(l*F(x+delta,L),P)); ay=add(D,sc(l*F(y+delta,L),P))
 direct=mm(mm(tr(ax),K),a0)
 rhs=add(sc(l*l*F(x+delta,L),mm(mm(tr(P),K),P)),sc(l,mm(mm(tr(D),K),P)))
 assert direct==rhs
 direct=mm(mm(tr(a0),K),ay)
 rhs=add(sc(l*l*F(y+delta,L),mm(mm(tr(P),K),P)),sc(l,mm(mm(tr(P),K),D)))
 assert direct==rhs
 n+=1
print("PASS full triangular matrix identity",n)
