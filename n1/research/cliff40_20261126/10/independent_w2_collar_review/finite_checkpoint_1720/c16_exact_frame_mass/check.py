from fractions import Fraction as F
from itertools import product
V=list(product(range(2),repeat=4))
E=[(x,tuple(v^(i==j) for i,v in enumerate(x)),j) for x in V for j in range(4)]
A={(0,0,0,0),(0,1,0,0),(0,0,1,0)}
assert len(E)==64 and sum(x in A or y in A for x,y,j in E)==20
n=24*43**4
ep=F(271829,100000)
p=F(1,n)**3; pp=F(43,n)**3
assert p/ep**40>F(76,10**43) and p*ep**40<F(43,10**8)
assert pp/ep**40>F(6,10**37) and pp*ep**40<F(34,1000)
print('PASS 20 incident labels; singleton posterior (7.6e-42,4.3e-7); 43^3 alias event (6e-37,.034)')
