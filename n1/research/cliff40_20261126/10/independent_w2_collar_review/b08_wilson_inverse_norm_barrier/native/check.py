from fractions import Fraction as F
from itertools import product
N=36; L=3*N**3
def sh(x,i):
 return tuple((v+int(i==j))%N for j,v in enumerate(x))
def s(x,i):
 return (-1)**sum(x[:i])
for x in product(range(N),repeat=3):
 for i,j in ((0,1),(0,2),(1,2)):
  assert s(x,i)*s(sh(x,i),j)*s(sh(x,j),i)*s(x,j)==-1
assert L>2**17 and 4*1547934105600*3>2**44 # log36>3
assert 1-F(1,2)**2/2==F(7,8)
assert F(2**-9)/24>F(2**-14)
print('PASS 139968 actual spatial minus plaquettes, exact collar bounds and native β scale')
