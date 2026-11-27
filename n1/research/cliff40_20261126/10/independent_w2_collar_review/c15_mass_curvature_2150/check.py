from fractions import Fraction as F
from itertools import product
u=[F(2),F(3),F(5)]
A=list(map(F,[1,5,2])); B=list(map(F,[1,-2,4])); M=list(map(F,[-2,1,3]))
r=[F(-1),F(1,2),F(1)]
phi=[(1-x*x)/3-x for x in r]
D={(i,j):sum(w*m**i*p**j for w,m,p in zip(u,M,phi))
   for i,j in product(range(2),repeat=2)}
N={(i,j):sum(w*(a*m**i+i*b)*p**j for w,a,b,m,p in zip(u,A,B,M,phi))
   for i,j in product(range(2),repeat=2)}
H={}
for i,j in sorted(D,key=sum):
    H[i,j]=(N[i,j]-sum(D[k,l]*H[i-k,j-l] for k,l in D
                       if (k or l) and k<=i and l<=j))/D[0,0]
def E(vals): return sum(w*v for w,v in zip(u,vals))/sum(u)
def ctr(xs): return [x-E(xs) for x in xs]
def prod(xs):
    n=F(1)
    for x in xs:n*=x
    return n
def connected(*xs):return E([prod(vals) for vals in zip(*map(ctr,xs))])
b=connected(B,phi); c=connected(A,M,phi)
assert H[1,1]==b+c and b!=0 and c!=0 and H[1,1]!=0
assert -1==min(phi) and max(phi)==1
osc=lambda v:max(v)-min(v)
assert abs(H[1,1])<=(osc(B)+osc(A)*osc(M))/2
print('PASS exact raw-quotient/connected score equality; contact',b,'linked',c,'total',H[1,1])
