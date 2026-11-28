from fractions import Fraction as F
from itertools import product
vs=list(product(range(-2,3),repeat=2))
def p(a):
    u=(3*a[0]+4*a[1])/25
    return (3*u,4*u)
def q(a):
    b=p(a)
    return tuple(x-y for x,y in zip(a,b))
def s(a,b): return 2*a[0]*b[0]-3*a[1]*b[1]
def g(a): return 2*a[0]**2+3*a[1]**2
for aa,bb in product(vs,repeat=2):
    a,b=tuple(map(F,aa)),tuple(map(F,bb))
    pp,qq,qp,pq=s(p(a),p(b)),s(q(a),q(b)),s(q(a),p(b)),s(p(a),q(b))
    assert s(a,b)-pp==qq+qp+pq
    for f0,f1 in ((q,q),(q,p),(p,q)):
        assert s(f0(a),f1(b))**2<=g(f0(a))*g(f1(b))
print("PASS 2500 exact signed dropped-block and weighted Cauchy controls")
for m,dp,rp in [(F(1,2),F(3),F(-1,8)),(F(-1,4),F(3),F(1,16))]:
    ed,er=F(1,4),F(1,8)
    sg=1 if m>0 else -1
    assert sg*(m*dp+rp)>abs(m)*ed+er
    for d,r in product((dp-ed,dp+ed),(rp-er,rp+er)):
        assert sg*(m*d+r)>0
for tau,b,c in product(vs,vs,range(-2,3)):
    def cross(x):return x[0]*tau[1]-x[1]*tau[0]
    assert cross(tuple(x+c*t for x,t in zip(b,tau)))==cross(b)
print("PASS signed endpoint margin and 3125 Ward-parallel cancellation examples")
