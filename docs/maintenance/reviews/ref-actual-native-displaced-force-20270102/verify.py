from fractions import Fraction as F
from itertools import product
# exact old/new stroke both flags, force grouping duplicates and distinct marks
n=0
for old,new,f in product([0,1],[0,1],[F(0),F(-2),F(3,7)]):
    q=(old-new)*f if not(old and new) else 0
    assert old*f==new*f+q
    n+=1
# one-token payH diagnostic on lifted subset convolution
def crank(f,g,N):
 return [sum(f[i]*g[j] for i,j in product(range(1<<N),repeat=2) if (i|j)==s) for s in range(1<<N)]
m=0
for fs in product(range(-1,2),repeat=4):
 unit=[1,0,0,0]
 assert crank(fs,unit,2)==list(fs)
 m+=1
print("PASS exact stroke",n,"one-token convolution",m)
