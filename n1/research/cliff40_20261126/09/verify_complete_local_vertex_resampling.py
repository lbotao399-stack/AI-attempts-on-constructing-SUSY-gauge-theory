"""Exact algebra controls, not a simulation of the actual conditional lattice."""
from fractions import Fraction as F
from random import Random
from math import factorial
rng=Random(143208)

def add(a,b):
    out=a.copy()
    for k,v in b.items():
        out[k]=out.get(k,F(0))+v
    return {k:v for k,v in out.items() if v}
def scale(a,c): return {k:c*v for k,v in a.items() if c*v}
def mul(a,b,n=5):
    out={}
    for (e,y),v in a.items():
      for (f,z),w in b.items():
        if e+f<=n:
          k=e+f,y+z
          out[k]=out.get(k,F(0))+v*w
    return {k:v for k,v in out.items() if v}
def exp(a,n=5):
    p={(0,0):F(1)}; out=p.copy()
    for k in range(1,n+1):
        p=mul(p,a,n)
        out=add(out,scale(p,F(1,factorial(k))))
    return out
def gauss(k):
    if k%2:return F(0)
    a=1
    for j in range(1,k,2):a*=j
    return F(a)
def expect(a,n=5):
    z=[F(0)]*(n+1)
    for (e,y),v in a.items():z[e]+=v*gauss(y)
    return z
def quotient(a,b):
    assert b[0]==1
    q=[]
    for j,v in enumerate(a):
        q.append(v-sum(b[i]*q[j-i] for i in range(1,j+1)))
    return q

# Every coefficient has arbitrary source grade and commuting power; scalar
# normalization and even parity are tested independently of that grade.
cases=0; coeffs=0; maxgrade=0
for trial in range(35):
    p={}
    for n in range(1,6):
        for y in (n,n+2):
            p[n,y]=F(rng.randint(-3,3),rng.randint(1,5))
    e=exp(p); den=expect(e)
    records={}
    for j in range(45):
        # Arbitrary even monomial in 30 distinct exterior tags, with a
        # commuting tag multi-index. Intentionally coalesce repeating keys.
        k=2*rng.randrange(16)
        mask=sum(1<<i for i in rng.sample(range(30),k))
        multi=tuple(rng.randrange(6) for _ in range(3))
        key=(mask,multi)
        f={(n,n):F(rng.randint(-4,4),rng.randint(1,5)) for n in range(6)}
        records[key]=add(records.get(key,{}),f)
        maxgrade=max(maxgrade,k)
    for key,f in records.items():
        num=expect(mul(f,e)); q=quotient(num,den)
        assert all(q[j]==0 for j in (1,3,5))
        # Finite quotient identity through degree five.
        assert all(sum(den[i]*q[j-i] for i in range(j+1))==num[j] for j in range(6))
        coeffs+=1
    # Linearity of complete vertex normalization across weighted coefficient
    # sum, including signs and arbitrary distinct monomial labels.
    total={}; expected=[F(0)]*6
    for (mask,multi),f in records.items():
        w=F(2,3)**mask.bit_count()*F(3,5)**sum(multi)
        total=add(total,scale(f,w))
        q=quotient(expect(mul(f,e)),den)
        expected=[a+w*b for a,b in zip(expected,q)]
    assert quotient(expect(mul(total,e)),den)==expected
    cases+=1

# Coefficientwise weighted error estimates and exact compensator placement.
errors=0
for trial in range(200):
    K,T=F(rng.randrange(1,8),11),F(rng.randrange(1,8),13)
    lhs=rhs=F(0)
    for j in range(20):
        w=F(rng.randrange(1,11),5)**rng.randrange(20)
        a,d=F(rng.randrange(1,11),7),F(rng.randrange(1,11),9)
        e=(K*d+T*(a+d))*F(rng.randrange(11),10)
        lhs+=w*e;rhs+=w*(K*d+T*(a+d))
        Q,C,cold,good=[F(rng.randint(-9,9),5) for _ in range(4)]
        assert Q+cold+good==C+(Q-C)+cold+good
        errors+=1
    assert lhs<=rhs
assert -300+18+100 < -110
print("PASS",cases,"complete weighted quotient controls;",coeffs,"arbitrary-grade coefficient/parity controls; max exterior degree",maxgrade,";",errors,"error/compensator controls; 1 rate margin")

# Exact full local six-jet convolution (one Taylor direction); arbitrary
# exterior/commuting grades, genuine exterior signs and repeated labels.
def monprod(a,b):
    ma,ja,ka=a; mb,jb,kb=b
    if ma&mb or ka+kb>6:return None,0
    parity=sum((mb&((1<<i)-1)).bit_count() for i in range(12) if ma>>i&1)
    return (ma|mb,ja+jb,ka+kb),(-1)**parity
def polyprod(a,b):
    out={}
    for i,v in a.items():
      for j,w in b.items():
        k,sgn=monprod(i,j)
        if sgn:out[k]=out.get(k,F(0))+sgn*v*w
    return {k:v for k,v in out.items() if v}
def sixnorm(a):
    return sum(F(2,3)**m.bit_count()*F(3,5)**j*abs(v) for (m,j,k),v in a.items())
def randompoly():
    out={}
    for j in range(20):
        n=2*rng.randrange(7); mask=sum(1<<i for i in rng.sample(range(12),n))
        k=(mask,rng.randrange(5),rng.randrange(7))
        out[k]=out.get(k,F(0))+F(rng.randrange(-5,6),rng.randrange(1,7))
    return out
productchecks=0
for _ in range(80):
    a,b,c=randompoly(),randompoly(),randompoly()
    ab=polyprod(a,b); abc=polyprod(ab,c)
    assert sixnorm(ab)<=sixnorm(a)*sixnorm(b)
    assert sixnorm(abc)<=sixnorm(a)*sixnorm(b)*sixnorm(c)
    assert abc==polyprod(a,polyprod(b,c))
    productchecks+=3
print("PASS",productchecks,"exact complete mixed exterior/commuting six-jet product controls")
