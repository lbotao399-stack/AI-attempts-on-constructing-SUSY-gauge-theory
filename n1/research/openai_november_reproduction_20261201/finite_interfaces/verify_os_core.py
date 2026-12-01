from fractions import Fraction as Q
from itertools import product

def add(a,b):
 return tuple(tuple(x+y for x,y in zip(u,v)) for u,v in zip(a,b))
def mul(a,b):
 return tuple(tuple(sum(x*y for x,y in zip(u,v)) for v in zip(*b)) for u in a)
def sc(a,c):
 return tuple(tuple(x*c for x in u) for u in a)
def ip(a,b):
 return sum(x*y for u,v in zip(a,b) for x,y in zip(u,v))
t=((Q(9,10),Q(0)),(Q(0),Q(4,5)))
a=((Q(2),Q(0)),(Q(0),Q(-3)))
b=((Q(0),Q(2,3)),(Q(-3,4),Q(0)))
t2=mul(t,t); histories=(t2,mul(a,t),mul(b,t),mul(mul(a,t),b))
Z=ip(t2,t2)
K=tuple(tuple(ip(x,y)/Z for y in histories) for x in histories)
z=sc(t2,0); cnt=0
for c in product(range(-2,3),repeat=4):
 w=z
 for x,y in zip(histories,c): w=add(w,sc(x,y))
 rhs=sum(c[i]*c[j]*K[i][j] for i in range(4) for j in range(4))
 assert rhs==ip(w,w)/Z>=0
 cnt+=1
for i,j in product(range(4),repeat=2):
 assert K[i][j]**2<= K[i][i]*K[j][j]
for i,j in product((0,1),(2,3)):
 assert K[i][j]==0
print(f'{cnt} exact AP reflected-history sums, 16 Cauchy, 4 even/odd orthogonality')
