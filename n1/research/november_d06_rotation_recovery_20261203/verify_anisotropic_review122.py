"""Independent finite audit: unequal-radius two-variable H^2 jets and sharp arithmetic.
Not a substitute for the cited single-cut Wilson magnetic moment."""
from fractions import Fraction as Q
from math import factorial
from itertools import product

assert Q(24,7) < sum(Q(5,4)**k/factorial(k) for k in range(5))
assert Q(10,7)**2>2 and Q(2,5)*Q(25,8)==Q(5,4)
# derivative sign of (8/5)arcsin r+log(1-r) on the entire physical interval
for n in range(712):
    r=Q(n,1000)
    assert (Q(64)*(1-r)**2 >= 25*(1-r*r))==(r<=Q(39,89))
for a in [Q(i,13) for i in range(-27,28)]:
    for d,D in product(range(6),repeat=2):
        for j in (Q(0),Q(1,2),Q(7,2)):
            p=lambda v,h:4*v*h+2*h*h+3*h
            assert abs(a)*(p(j+d,D)+p(j,d))==abs(a)*p(j,D+d)
# Real rational power series for Z=(theta/cos theta) z(w):
# (1-2 s w+w²)Z'(w)=1. Construct directly, not the sine series.
def Z(s,L):
    p=[Q(0),Q(1)]
    for k in range(1,L):
        p.append((2*s*k*p[k]-(k-1)*p[k-1])/(k+1))
    return p
def mul(a,b):
    n=len(a); return [sum((a[i]*b[k-i] for i in range(k+1)),Q(0)) for k in range(n)]
def powers(a):
    n=len(a); p=[Q(1)]+[Q(0)]*(n-1); out=[p]
    for _ in range(n-1):
        p=mul(p,a);out.append(p)
    return out
def expZ(q,z):
    # independent formal differential equation E'=q Z' E
    e=[Q(1)]
    for n in range(1,len(z)):
        e.append(q*sum(k*z[k]*e[n-k] for k in range(1,n+1))/n)
    return e
def col(i,n): return Q(((i*7+n*5)%9)-4,8)
d_joint=[(0,1),(1,0),(2,3),(3,1)]
L=7; cases=0
for s1,s2 in [(Q(3,5),Q(1,7)),(Q(9,41),Q(5,9)),(Q(1,9),Q(2,11))]:
    z1,z2=Z(s1,L),Z(s2,L); v1,v2=powers(z1),powers(z2)
    for h,gs in product(range(1,5),range(2,8)):
        good=[(i,j) for i,j in product(range(L+1),repeat=2) if i+j<=gs and j<=h]
        support=[(m,n) for m,n in good]
        cw={(m,n):sum(s1**i*s2**j*v1[m][i]*v2[n][j] for i,j in good) for m,n in support}
        assert cw[(0,0)]==1
        for i,k in product(range(4),repeat=2):
            # Matrix sandwich exp(F1 z1+F2 z2) A exp(-sum) B. A and B
            # deliberately not diagonal. Verify on every entry, hence for
            # coherent columns too. This tests the jet identity only.
            direct=collected=Q(0)
            for l in range(4):
                c=col(i,l)*col(l+2,k)
                q1=d_joint[i][0]-d_joint[l][0]
                q2=d_joint[i][1]-d_joint[l][1]
                e1,e2=expZ(q1,z1),expZ(q2,z2)
                direct+=c*sum(s1**m*s2**n*e1[m]*e2[n] for m,n in good)
                collected+=c*sum(w*q1**m*q2**n/(factorial(m)*factorial(n)) for (m,n),w in cw.items())
            assert direct==collected
            cases+=1
print(f'{cases} exact coupled-matrix rectangular/global-truncated jet entries, 5940 interval exponent identities, 712 sharp-derivative guards and exponential endpoint certificate; no physical input simulated.')
