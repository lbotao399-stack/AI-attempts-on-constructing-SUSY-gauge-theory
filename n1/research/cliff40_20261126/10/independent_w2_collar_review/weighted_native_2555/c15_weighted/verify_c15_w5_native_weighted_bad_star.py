from fractions import Fraction as F
from math import factorial
from itertools import product
l=2*sum(F(1,3)**(2*k+1)/(2*k+1) for k in range(24))
u=l+2*F(1,3)**49/(49*(1-F(1,9)))
def Zhi(r):
 v=r*r/4; n=18
 return sum(v**j/F(factorial(j)*factorial(j+1)) for j in range(n+1)) + v**(n+1)/F(factorial(n+1)*factorial(n+2))/(1-v/F((n+2)*(n+3)))
assert Zhi(4*u)<F(5,2) and Zhi(8*u)<15
assert 15*F(5,2)**2<94
vs=list(product((0,1),repeat=4))
swap=lambda x,i:tuple((v+(k==i))%2 for k,v in enumerate(x))
edges={(x,i,swap(x,i)) for x in vs for i in range(4)}
assert len(edges)==64 and len({frozenset((x,y)) for x,i,y in edges})==32
for a,b in ((0,2),(1,3)):
 cycles={frozenset((x,swap(x,a),swap(x,b),swap(swap(x,a),b))) for x in vs}
 assert len(cycles)==4 and all(len(c)==4 for c in cycles)
C=2*554659*94**4
assert C==86609887480928
assert F(1,18)-F(1,24*3**4*4)>F(1,19)
assert F(144)>133+F(288,4225)
assert F(216,4**7)<F(1,2)
d=F(1,8*C)
A=216*(24*C)**7*4225*2**95
B=F(1,2)*(d*d/281)**96
r=2*A/B
assert r.denominator==1
k=2*((r.numerator.bit_length()+8)//9)
assert k==2384 and F(1,2**k)<min(F(1,4225),d*d/280)
assert F(A,2**(9*k//2))<B/2
print("PASS native gauge 4-cycle topology, true symptomatic seven-column bound, exact signed radius 2^-2384")

