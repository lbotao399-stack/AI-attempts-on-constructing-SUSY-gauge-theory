from fractions import Fraction as F
from itertools import permutations, product
ps=list(permutations(range(4))); xs=list(product(range(-1,2),repeat=4))
def u(x): return x*x+x+1
a,d,c0,c3=2,3,5,7; mu=F(2,3); ubar=F(5,3)
for x in xs:
    c=F(0)
    for z in xs:
        Az=F(a*z[0]*z[1]+d*z[3]*z[2],2)+c0*z[0]+c3*z[3]; Bz=z[0]*(u(z[1])+ubar)/2
        for p in ps:
            r={k:i for i,k in enumerate(p)}
            t1=z[1] if r[1]<r[0] else x[1]; t2=z[2] if r[2]<r[3] else x[2]
            P0=(z[0]-x[0])*(a*t1+c0); P3=(z[3]-x[3])*(d*t2+c3); R=(z[0]-x[0])*u(t1)
            c += ((1 if r[3]<r[0] else -1)*P3*R+Az*R-Bz*(P0+P3))
    c=-c/(len(xs)*len(ps))
    target=F(a,2)*mu*ubar*x[1]-F(d,6)*x[0]*x[3]*x[2]*ubar-F(c0,2)*mu*(u(x[1])-ubar)-F(c3,6)*x[0]*x[3]*(ubar-u(x[1]))
    assert c==target,(x,c,target)
print('PASS',len(xs),'exact ordered frame identities')
