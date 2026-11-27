from fractions import Fraction as F
from itertools import product
def plus(z,w):return z[0]+w[0],z[1]+w[1]
def conjug(z):return z[0],-z[1]
def times(z,w):return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def scale(q,z):return q*z[0],q*z[1]
l=(F(1),F(1,2),F(1,7)); Z=sum(x**36 for x in l)
E={(0,1):(1,2),(1,0):(-2,3),(0,2):(1,4)}
M={(0,1):(-2,5),(1,0):(3,1),(0,2):(3,2)}
kk=set(E)|set(M); P={k:plus(E[k],M[k]) for k in kk}; Q={k:plus(M[k],scale(-1,E[k])) for k in kk}
def h(X,Y,d,mask):
    q=(F(0),F(0))
    for (r,s),a in X.items():
        if not mask(l[r],l[s]):continue
        q=plus(q,scale(l[r]**(34-d)*l[s]**(d-2)/Z,times(a,conjug(Y[r,s]))))
    return q
J=lambda r,s:F(101,100)<max(r,s)/min(r,s)<2816
for d in (11,13):
    g=h(M,E,d,J)
    assert g==conjug(h(E,M,d,J))
    assert 4*g[0]==h(P,P,d,J)[0]-h(Q,Q,d,J)[0]
    assert g!=h(M,E,36-d,J)
xs=[F(2)]+[1+F(i,10000) for i in range(1,30)]
w=[]
for i,x in enumerate(xs):
    y=x**14
    for j,z in enumerate(xs):
        if j!=i:y/=x-z
    w.append(y)
assert all(sum(v*x**j for x,v in zip(xs,w))==0 for j in range(-14,15))
assert sum(v*(x**-5-x**-7) for x,v in zip(xs,w) if J(x,1))==w[0]*(xs[0]**-5-xs[0]**-7)!=0
print('PASS native arc polarization and order checks; exact Laurent hard-window obstruction')
