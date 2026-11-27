from fractions import Fraction as F
from itertools import product
sites=list(product((0,1),repeat=4))
shift=lambda x,k: tuple((a+(i==k))%2 for i,a in enumerate(x))
a=(0,0,0,0); b=(1,0,0,0)
E=[(x,k,shift(x,k)) for x in sites for k in range(4)]
common=[(x,k,y) for x,k,y in E if {x,y}=={a,b}]
seam=[(x,k,y) for x,k,y in E if k==0 and x[0]==1]
assert len(seam)==8 and len(common)==2 and len(set(common)&set(seam))==1
Z=lambda J:sum(F(2)**(5*s+5*t+J*s*t) for s,t in product((-1,1),repeat=2))/4
def c(J):
    w={(s,t):F(2)**(5*s+5*t+J*s*t)/(4*Z(J)) for s,t in product((-1,1),repeat=2)}
    av=lambda g:sum(p*g(s,t) for (s,t),p in w.items())
    return av(lambda s,t:s*t)-av(lambda s,t:s)*av(lambda s,t:t)
assert c(2)==F(835584,219956435405) and c(0)==0
r=F(2)**(-14)*Z(0)/Z(2)
assert 0<r<F(2)**(-14)
print("PASS exterior-paired seam labels and exact positive/zero angle contacts; exact flat density quotient",r)

