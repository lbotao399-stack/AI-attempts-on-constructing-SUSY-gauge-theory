from fractions import Fraction as F
from itertools import product
L=3; N=6; vf=N**4; vc=(N//L)**4
assert vf==1296 and 4*vf==5184 and vc==16
assert F(4,L**3*(L*L-1))==F(1,54)
assert F(1,2)-F(16,128)-F(1,108)>F(1,3)
# Six genuine fine plaquettes per positive original link.
x=(0,0,0,0); e=(x,0)
step=lambda x,j:tuple((v+(i==j))%6 for i,v in enumerate(x))
n=0
for a in product(range(6),repeat=4):
 for i,j in ((i,j) for i in range(4) for j in range(i+1,4)):
    n+= e in ((a,i),(step(a,i),j),(step(a,j),i),(a,j))
assert n==6
assert 1+3*108==325 and 12*vf//2==7776 and 12*vc//2==96
B=F(1,(24*128**3)**5184 * 2**(192*vf+128)*1080**7776)
C=2**320*325**24
beta=B*F(1,4)**96
x=beta/(2*109**96*5184*C)
m=x*x
assert 0<m<F(1,108)
assert beta-109**96*5184*C*x==beta/2
print("PASS actual N6 combinatorial constants, exact finite sign margin; negative radius denominator bits",m.denominator.bit_length())

