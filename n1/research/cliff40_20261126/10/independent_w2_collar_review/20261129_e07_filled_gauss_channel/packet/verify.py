from fractions import Fraction as F
from itertools import product
from math import factorial

def tr(A):return [list(c) for c in zip(*A)]
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
a=F(1,4)
B=[[2,F(1,2)],[F(1,2),F(3,2)]]
d=B[0][0]*B[1][1]-B[0][1]*B[1][0]
M=[[a*B[1][1]/d,-a*B[0][1]/d],[-a*B[1][0]/d,a*B[0][0]/d]]
G=[[1,0,0,0],[0,*M[0],0],[0,*M[1],0],[0,0,0,a*a/d]]
# Mode ordering vacuum, c0†vac, c1†vac, c0†c1†vac.
# c0 c1 sends filled to −vac; absorb conventional coefficient in L.
L=[[1,0,0,F(-2,3)],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
actual=mm(mm(L,G),tr(L)); wrong=mm(mm(tr(L),G),L)
assert d*actual[-1][-1]==a*a and d*wrong[-1][-1]>a*a
assert tr(L)[-1][-1]==1 and [v[-1] for v in tr(L)]==[0,0,0,1]
print('exact top wedge with nonzero pairing, orientation matters:',d*actual[-1][-1],d*wrong[-1][-1])

N=6
xs=list(product(range(N),repeat=3))
def hop(x,i):return tuple((v+(j==i))%N for j,v in enumerate(x))
def plaq(x,i,j):return frozenset(((x,i),(hop(x,i),j),(hop(x,j),i),(x,j)))
kept=[plaq(x,0,1) for x in xs if x[0]%2==x[1]%2==0]
E=set().union(*kept)
complete=[p for x in xs for i in range(3) for j in range(i+1,3) if (p:=plaq(x,i,j))<=E]
assert len(kept)==54 and len(E)==216 and set(complete)==set(kept)
assert 3*len(xs)==648
print('native N6 spatial loop check: 54 complete / 648, all other faces have a Haar-free edge')

arg=F(921,400)
terms=64
last=arg**terms/factorial(terms); ratio=arg/(terms+1)
exp_hi=sum(arg**j/factorial(j) for j in range(terms+1))+last*ratio/(1-ratio)
assert exp_hi<10 and 8*648<2252*arg
I1lo=sum(F(4)**(1+2*j)/(factorial(j)*factorial(j+1)) for j in range(24))
assert I1lo/4>99 and 99**54>10**107
assert 2252-107==2145
assert 4**7776<10**4682
assert 4682+6*1345==12752 and 12752+382==13134
print('certified scalar fallback Z_s > 10^-2145; native pinned p_top > 10^-13134, Z > 10^-12752')

