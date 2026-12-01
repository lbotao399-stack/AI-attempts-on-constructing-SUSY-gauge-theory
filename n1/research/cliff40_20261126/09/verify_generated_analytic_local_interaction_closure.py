"""Exact finite proxies for normalized same-law interacting log and side budget."""
from fractions import Fraction as F
from random import Random
from itertools import product
from math import factorial
R=Random(14320821)
one={0:F(1)}; theta=4
def add(a,b):
    c=dict(a)
    for i,v in b.items():
        c[i]=c.get(i,F(0))+v
        if not c[i]:del c[i]
    return c
def sc(a,v):return {i:x*v for i,x in a.items() if x*v}
def mul(a,b):
    c={}
    for i,u in a.items():
        for j,v in b.items():
            if not i&j:c=add(c,{i|j:u*v})
    return c
def sm(xs):
    c={}
    for x in xs:c=add(c,x)
    return c
def prod(xs):
    p=one
    for x in xs:p=mul(p,x)
    return p
def inv(a):
    b=a[0];x=add(sc(a,1/b),{0:-F(1)});p=one;s=one
    for n in range(1,4):
        p=mul(p,sc(x,-1));s=add(s,p)
    return sc(s,1/b)
def ratio(a,b):return mul(a,inv(b))
def normalize(a):return sc(a,1/a[0])
def lognorm(a):
    x=add(normalize(a),{0:-F(1)});p=one;s={}
    for k in range(1,4):
        p=mul(p,x);s=add(s,sc(p,F((-1)**(k+1),k)))
    return s
def nomark(a):return {i:x for i,x in a.items() if not i&theta}
def mark(a):return {i^theta:x for i,x in a.items() if i&theta}
def randompoly(scale,body):
    return add({0:body},sm({i:F(R.randrange(-3,4))*scale} for i in range(1,8)))
def norm(a):return sum(abs(x) for x in a.values())
for _ in range(300):
    w=[F(R.randrange(1,10)) for i in range(3)];w=[v/sum(w) for v in w]
    K=[randompoly(F(1,200),F(1)) for i in w]
    inputs=[];totals=[]
    for i in w:
        f=[randompoly(F(1,1000),F(R.randrange(-1,2),100)) for _j in range(3)]
        inputs.append(prod(add(one,v) for v in f))
        totals.append(sum(norm(v) for v in f))
    Z0=sm(sc(k,p) for k,p in zip(K,w))
    ZI=sm(sc(mul(k,i),p) for k,i,p in zip(K,inputs,w))
    # Independent common leading full source factor and scalar (cancel only in relative log)
    Rc=randompoly(F(3),F(1));lead=F(R.randrange(1,10),3)
    U=sc(ratio(Z0,Rc),1/lead);V=sc(ratio(ZI,Rc),1/lead)
    delta=add(lognorm(ZI),sc(lognorm(Z0),-1))
    assert delta==add(lognorm(V),sc(lognorm(U),-1))
    assert delta==lognorm(ratio(V,U))
    # Exact single-mark log and telescoping inverse identity
    u,v=nomark(U),nomark(V);a,b=mark(U),mark(V)
    diff=add(ratio(b,v),sc(ratio(a,u),-1))
    rhs=add(ratio(add(b,sc(a,-1)),v),ratio(mul(a,add(u,sc(v,-1))),mul(u,v)))
    assert diff==rhs==mark(delta)
    assert delta.get(0,0)==0
print("PASS 300 same-law interacting source normalization/common factor/marked log identities")

def prodnum(xs):
    p=F(1)
    for x in xs:p*=x
    return p
for _ in range(600):
    fs=[randompoly(F(1,1000),F(R.randrange(-1,2),1000)) for j in range(R.randrange(1,8))]
    I=prod(add(one,v) for v in fs)
    assert norm(add(I,{0:-F(1)}))<=prodnum(1+norm(v) for v in fs)-1
    a=sum(norm(v) for v in fs);m=len(fs)
    # Complete selected product elementary symmetric sum has factorial upper bound.
    assert prodnum(1+norm(v) for v in fs)<=sum(a**k/F(factorial(k)) for k in range(m+1))
print("PASS 600 exact complete interacting product coefficient envelopes")

# Linear response is for the same joint original finite law, not independent local averages.
K=[{0:F(1),1:F(2)},{0:F(1),1:F(-1)}];p=[F(1,2),F(1,2)]
f=[{0:F(1,4),2:F(1)},{0:F(-1,5),2:F(3)}]
g=[{0:F(1,10),1:F(2)},{0:F(2,5),1:F(-2)}]
def op(Fs):return sm(sc(mul(k,a),w) for k,a,w in zip(K,Fs,p))
assert op([add(x,y) for x,y in zip(f,g)])==add(op(f),op(g))
assert op([mul(x,y) for x,y in zip(f,g)])!=mul(op(f),op(g))
ZI=op([add(one,x) for x in f]);Z0=op([one,one])
assert normalize(ZI)!=sc(ZI,1/Z0[0]) # wrong scalar denominator
print("PASS 2 negative controls: independent averages and wrong scalar body")

for _ in range(1200):
    e=F(R.randrange(1,10),100);R0=F(R.randrange(2,12))
    c=F(R.randrange(1,7),3);C=F(R.randrange(1,7),3);n=R.randrange(1,20)
    d=e*R0/(1+20*n)
    assert C*n*d*d<=c*e*e*R0*R0/2
    assert c*e*e*R0*R0-C*n*d*d>=c*e*e*R0*R0/2
    # rational complex symmetric quadratic with real positive diagonal and
    # uniformly small imaginary mixed block: explicit Young inequality.
    a,b=F(R.randrange(-20,21),3),F(R.randrange(-20,21),3)
    P=F(R.randrange(2,6));Q=F(R.randrange(-3,4),10)
    re=P*(a*a-b*b)-2*Q*a*b
    assert re>=P*a*a/2-(P+2*Q*Q/P)*b*b
print("PASS 1200 shrinking-side energy/complex quadratic Young controls")
