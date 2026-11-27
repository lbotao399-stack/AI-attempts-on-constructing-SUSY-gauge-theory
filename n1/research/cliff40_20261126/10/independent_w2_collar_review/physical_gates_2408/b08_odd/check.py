from fractions import Fraction as F
from itertools import product
def qm(a,b):
    w,x,y,z=a; t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
r=(0,0,0,1)
for h in [F(0),F(1,100),F(-1,100)]:
    a=(1-h*h/4)/(1+h*h/4); b=h/(1+h*h/4)
    x=(a,b,0,0); y=(a,0,b,0)
    assert sum(v*v for v in x)==1 and qm(x,r)[0]==qm(y,r)[0]==0
    assert qm(qm(x,y),r)[0]==-b*b
# Native 36-spin correlation at any rational non-unit wall fugacity control.
u=F(1,10**8); c=(1-u)/(1+u)
corr=(c**7+c**29)/(1+c**36)
assert 0<corr<1
# Exact paired identity in a periodic 6-spin law, no approximate exp/tanh.
n=6; H=[F(2),1,1,1,1,1]; J=[F(2)]*n
cube=list(product((1,-1),repeat=n))
K=lambda s: __import__('math').prod(j**(s[t]*s[(t+1)%n]) for t,j in enumerate(J))
L=lambda s: __import__('math').prod(F(h)**s[t] for t,h in enumerate(H))
Z=sum(K(s)*L(s) for s in cube)
lhs=sum(s[3]*K(s)*L(s) for s in cube)/Z
rhs=sum(s[3]*K(s)*(L(s)-1/L(s)) for s in cube if s[0]==1)/Z
assert lhs==rhs
print("PASS exact native quaternion quadratic field; positive 36-spin correlation; rational paired identity")
