from fractions import Fraction as F
from math import factorial
D=48
N=lambda m:(D-abs(m)+1)*(D-abs(m)+2)//2
assert [sum(N(m)**2 for m in range(-r,r+1)) for r in range(3)]==[1500625,4266577,6811345]
r=F(1,1024); transverse=2*r/(1+r*r); rho=4*r
assert transverse<F(1,256) and rho==F(1,256)
delta=600*43**4*21*F(1,10**22)
assert 2*transverse-2*delta>0
alpha=rho*rho/4
for m, ceiling in ((0,F(8,10**6)),(1,F(8,10**12)),(2,F(4,10**18))):
 e=2/(1-rho*rho/2)*alpha**(m+1)/factorial(m+1)**2/(1-alpha/(m+2)**2)
 assert e<ceiling
 print(m,float(e))
R=F(11,2)
Zlo=sum((R*R/4)**k/F(factorial(k)*factorial(k+1)) for k in range(6))
assert F(256)/Zlo<19
assert (F(19,256**2))**2<F(9,10**8)
from itertools import product
sites=list(product((0,1),repeat=4))
step=lambda x,i:tuple((v+(j==i))%2 for j,v in enumerate(x))
a,b,c,d=(0,0,0,0),(1,0,0,0),(0,1,0,0),(1,1,0,0)
o1=step(a,2);o2=step(d,3); face={a,b,c,d}
adj=lambda x,y:sum(p!=q for p,q in zip(x,y))==1
assert not adj(o1,o2)
assert [x for x in face if adj(x,o1)]==[a] and [x for x in face if adj(x,o2)]==[d]
assert sum({x,step(x,i)}=={a,o1} for x,i in product(sites,range(4)))==2
assert sum({x,step(x,i)}=={d,o2} for x,i in product(sites,range(4)))==2
print("PASS nonflat external defect bounds, native independent two exterior fibers, strict charge remainder and cylinder probability")


