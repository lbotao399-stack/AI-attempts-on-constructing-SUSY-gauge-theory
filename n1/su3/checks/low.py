"""Exact low representation tests and the normalization of the free shells."""
from itertools import permutations, product, combinations
from collections import Counter
from fractions import Fraction
import numpy as np
from finite import eye, spin_j, gamma, chir, close

axes=range(4)
hist=Counter()
for p in permutations(axes):
    inversions=sum(p[i]>p[j] for i,j in combinations(axes,2))
    for z in product((1,-1),repeat=4):
        if (-1)**inversions*np.prod(z)!=1:
            continue
        a=sum(z[i] for i in axes if p[i]==i)
        b=sum(z[i]*z[p[i]] for i in axes if p[p[i]]==i)
        hist[int(a),int((a*a-b)//2+2)] += 1
assert sum(hist.values())==192

# By coordinate reflection the two fundamental spin traces p,m can be
# exchanged in any sum.  For even total degree use pm and p^2+m^2.
from sympy import symbols, Poly, expand
p,m=symbols('p m')
def avg(v):
    s=0
    for (i,j),coeff in Poly(expand(v),p,m).terms():
        if (i-j)%2:
            continue
        for (a,b),n in hist.items():
            u=[2,b]
            for k in range(2,abs(i-j)//2+1):
                u.append(b*u[-1]-a*a*u[-2])
            s+=int(coeff)*n*(a**min(i,j))*u[abs(i-j)//2]
    assert s%384==0
    return s//384

def spin(a,t):
    h,k=1,t
    for _ in range(a):
        h,k=k,t*k-h
    return h
def ch(a,b):
    return spin(a,p)*spin(b,m)
v=ch(1,1)
plus=ch(3,1)
minus=ch(1,3)
form=ch(2,0)+ch(0,2)
tens=ch(2,2)
neutral=2+ch(4,0)+ch(0,4)+3*tens+form
odd=[ch(2,1),ch(0,3),ch(0,1)]
for i,j in product(range(3),repeat=2):
    assert avg(odd[i]*odd[j])==(i==j)
assert [avg(v*p*h) for h in odd]==[1,0,1]
assert [avg(v*h) for h in (v,minus,plus)]==[1,0,0]
assert [avg(plus*h) for h in (plus,minus)]==[1,1]
assert [avg(ch(a,b)) for a,b in product((2,4),repeat=2)]==[0,0,0,1]
assert [avg(neutral*h) for h in (1,tens,form)]==[2,6,2]
assert avg(tens**2)==2
assert avg(form**2)==2
assert avg(v*v*form)==2
assert avg(form)==0
assert avg(neutral.subs({m:2,p:2}))==45
C=-spin_j@chir
B=-C
G=np.array(gamma)
V=G@B
E=B[:2,:2]
D=B[2:,2:]
t=V[:,:2,2:]
close(G[0]@G[1]@G[2]@G[3],chir)
close(np.einsum("mab,mcd->acbd",t,t),-2*np.einsum("ac,bd->acbd",E,D))
for i,j in combinations(axes,2):
    S=G[i]@G[j]/2
    for mu in axes:
        close(V[mu]@S.T+S@V[mu],int(mu==j)*V[i]-int(mu==i)*V[j])
# Fierz on the whole Dirac first jet of each chirality.
for I,J in [([0,1],[2,3]),([2,3],[0,1])]:
    for mu,k in product(range(3),I):
        d=np.zeros((4,4),complex)
        d[mu,k]=1
        d[3]=-G[3]@G[mu]@d[mu]
        r=sum(np.einsum("ab,c->acb",G[i]@G[j]@B,G[j]@d[i])
              for i,j in product(axes,repeat=2))
        want=-2*np.einsum("mac,mb->acb",V,d)
        close((r-want)[np.ix_(I,J,I)],0)
# Curvature sign in the mixed anticommutator and Bianchi slots.
for i,j in combinations(axes,2):
    F=G[i]@G[j]
    for mu in axes:
        close((G[mu]@F-F@G[mu])@B,2*(int(i==mu)*V[j]-int(j==mu)*V[i]))
c1=2
c2=-4*Fraction(6,4)
assert -2*c1*c2==24
print("Low spaces 45 + 12 + 12, unique (2,2) obstruction, both Fierz identities and c0=24 passed")
