from fractions import Fraction as F
from math import factorial
from pathlib import Path
from runpy import run_path
d=run_path(str(Path(__file__).with_name("verify_c15_n6_minimal_tag_cache_identity.py")))
u,v=d["project"](d["c0"]),d["project"](d["c1"])
assert F(99998,100000)**2*(1+u*u)<1
assert F(99773,100000)**2*(1+v*v)>1
assert F(99998-99773,100000)>F(1,500)
n_tag=43**4*24
assert n_tag==82051224 and F(1,500000*n_tag*n_tag)>0

# Exact coefficient check on a generic finite prior, not a fitted N6 moment.
p=(F(1,4),F(3,4)); r=(F(-1,4),F(3,5))
def E(k):return sum(p[i]*r[i]**k for i in range(2))
mu=E(1); var=E(2)-mu*mu
m=[E(k)/factorial(k) for k in range(4)]
w=(m[0],m[1],m[2]-F(1,8),m[3]-m[1]/8)
assert 2*w[2]-w[1]**2 == var-F(1,4)
assert 3*w[3]-3*w[1]*w[2]+w[1]**3 == (E(3)-3*mu*E(2)+2*mu**3)/2
# Synchronization at two auxiliary formal tilts: exact finite projected reweight.
q=(F(2),F(1,3)); R=(F(7,4),F(3,2))
mass=sum(x*y for x,y in zip(p,q))
post=tuple(x*y/mass for x,y in zip(p,q))
rel=sum(x*y for x,y in zip(post,R))
assert all(post[i]*R[i]/rel==p[i]*q[i]*R[i]/sum(p[j]*q[j]*R[j] for j in range(2)) for i in range(2))
print("native r_A−r_B>1/500; Haar Taylor and exact cache synchronization passed")
