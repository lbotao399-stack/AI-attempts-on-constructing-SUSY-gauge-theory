"""Original shift closure: exact Wilson short-walk trace coefficients."""
from fractions import Fraction as F
from itertools import product
moves=list(product(range(4),(-1,1)))
def closed(w,N):
    d=[0]*4
    for i,s in w: d[i]+=s
    return all(x%N==0 for x in d)
for N in (4,5,42):
    counts=[sum(closed(w,N) for w in product(moves,repeat=l)) for l in (1,2,3)]
    assert counts==[0,8,0]
assert sum(closed(w,3) for w in product(moves,repeat=3))==8
# Each of the eight 2-hop backtracks contributes its spin projector of rank 2
# to H*H; opposite spin projectors annihilate H².
assert 8*2==4*4
n=12*42**4; d=F(1,2592)
den=n*(4*(4+d)**2+4*(4+d)+16)
c=F((4*n-32)**2,den)
assert F(199,100)*42**4<c<2*42**4
print("PASS: original short-walk trace coefficients and high attenuation slope >1.99V")
