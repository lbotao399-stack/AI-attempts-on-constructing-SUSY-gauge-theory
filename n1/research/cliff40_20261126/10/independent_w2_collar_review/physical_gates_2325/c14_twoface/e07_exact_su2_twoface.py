from fractions import Fraction as Q
from math import factorial
from itertools import product

def I(n,N=160):
 t=Q(4**n,factorial(n)); s=t
 for j in range(1,N+1):t*=Q(16,j*(n+j));s+=t
 return s,s+t*Q(16,(N+1)*(N+n+1))/(1-Q(16,(N+2)*(N+n+2)))
a,b=I(3),I(1); u=(a[0]/b[1],a[1]/b[0])
r=u[0]**4,u[1]**4
pair=(1-18*r[1],1-18*r[0])
assert Q('-1.187')<pair[0]<=pair[1]<Q('-1.185')
ratio=tuple((1-18*k)/(1+18*k) for k in r[::-1])
share=(1/(1+18*r[1]),1/(1+18*r[0]))
print('u2^4:',[float(k)for k in r])
print('two-face cross center-only:',[float(x)for x in pair],'true trivial 1')
print('same-cut diagonal-normalized cross:',[float(x)for x in ratio],'true trivial 1')
print('true n=0 share one-step weighted positive:',[float(x)for x in share],'center-only share 1')
# Verify the two native plaquettes on a periodic N=6 cube share just one edge,
# so each loop has an exclusive Haar integration edge and cross inner product is exactly 0.
def shift(x,a):
 y=list(x);y[a]=(y[a]+1)%6;return tuple(y)
x=(0,0,0)
def face(x,a,b):
 return {(x,a),(shift(x,a),b),(shift(x,b),a),(x,b)}
p,q=face(x,0,1),face(x,0,2)
assert len(p)==len(q)==4 and len(p&q)==1
assert all(len(f)==4 for f in (p,q))
print('native true SU2 Haar face overlap verified: 1 shared, 3 private edges each')
