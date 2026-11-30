"""Exact auxiliary local moving-path coordinate checks; not lattice simulation."""
from fractions import Fraction as F
from random import Random
rng=Random(143208)
zero={};one={(0,0):F(1)};t={(1,0):F(1)};y={(0,1):F(1)}
def add(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,s):return {k:v*s for k,v in a.items()if v*s}
def mul(a,b):
    c={}
    for (e,f),v in a.items():
      for (g,h),w in b.items():
        if e+g<=2:
          k=(e+g,f+h);c[k]=c.get(k,F(0))+v*w
    return {k:v for k,v in c.items()if v}
def power(a,n):
    p=one
    for _ in range(n):p=mul(p,a)
    return p
def moment(k):
    if k%2:return 0
    p=1
    for j in range(1,k,2):p*=j
    return p
def expect(a):
    v=[F(0)]*3
    for (e,f),c in a.items():v[e]+=c*moment(f)
    return v
def quotient(a,b):
    assert b[0]==1
    q=[]
    for e,v in enumerate(a):q.append(v-sum(b[i]*q[e-i]for i in range(1,e+1)))
    return q
def rc():return F(rng.randrange(-5,6),rng.randrange(1,6))
checks=0
for _ in range(40):
    X,c,d=rc(),rc(),rc()
    # Physical moving target a*=tX, physical normalized source (a+d a²)/t.
    z=add(scale(one,X),y)
    original=add(z,scale(mul(t,power(z,2)),d))
    # Alternative local coordinate a=u+c u², u=t(X+Y); actual Jacobian.
    A=add(z,scale(mul(t,power(z,2)),c))
    transformed=add(A,scale(mul(t,power(A,2)),d))
    P=add(scale(mul(t,mul(y,power(z,2))),-c),
          scale(mul(power(t,2),power(z,4)),-c*c/2))
    density=add(add(one,P),scale(power(P,2),F(1,2)))
    jac=add(one,scale(mul(t,z),2*c))
    weight=mul(density,jac)
    den=expect(weight)
    for k in range(13):
        lhs=expect(power(original,k))
        rhs=quotient(expect(mul(weight,power(transformed,k))),den)
        assert lhs==rhs
        checks+=1
# Physical endpoint and finite normalized log algebra controls.
for _ in range(300):
    eps=F(rng.randrange(1,9),9); v=rc()
    assert eps*(v/eps)==v
    q=F(rng.randrange(1,100),200); H=abs(rc())
    assert H*q**3/(1-q)<=2*H*q**3
print("PASS",checks,"exact moving-target nonlinear-coordinate normalized moments (orders ≤12); 300 endpoint/geometric bounds")
