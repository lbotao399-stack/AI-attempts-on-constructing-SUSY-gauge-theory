"""Exact truncated commuting and exterior controls for new single Q spectator."""
from fractions import Fraction as F
from itertools import product
from math import factorial
# key (t degree, J power, exterior mask), odd theta bit 0, lambda bit 1.
def add(*xs):
    d={}
    for x in xs:
        for k,v in x.items(): d[k]=d.get(k,F(0))+v
    return {k:v for k,v in d.items() if v}
def scale(x,a): return {k:a*v for k,v in x.items() if a*v}
def mul(x,y):
    d={}
    for (t,j,a),v in x.items():
        for (u,k,b),w in y.items():
            if t+u>2 or j+k>5 or a&b: continue
            sign=(-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
            key=(t+u,j+k,a|b)
            d[key]=d.get(key,F(0))+sign*v*w
    return {k:v for k,v in d.items() if v}
one={(0,0,0):F(1)}
theta={(0,0,1):F(1)}
def exp(x):
    term=one; out=one
    for i in range(1,9):
        term=mul(term,x); out=add(out,scale(term,F(1,factorial(i))))
    return out
def inv_t(x):
    q=add(x,scale(one,-1))
    assert all(t>0 for t,j,a in q)
    return add(one,scale(q,-1),mul(q,q))
def q(x,b,c):
    # actual derivation on even proof scalar x is represented by t*(b+c*t)*lambda.
    # Q acts only on this scalar variable; J,t,lambda and theta inert.
    d={}
    for n,val in x.items():
        if n:
            d=add(d,{(1,n-1,2):F(n)*val*b,(2,n-1,2):F(n)*val*c})
    return d
count=0
for a,b,c,d,e in product(range(-2,3),repeat=5):
    # exact Q of exp(J a) viewed as formal polynomial in a with Q a=t*lambda*(b+c*t)
    s={(0,1,0):F(a)}; qs={(1,1,2):F(b),(2,1,2):F(c)}
    E=exp(s); QE={}
    for j in range(1,6):
        QE=add(QE,{(1,j,2):F(a**(j-1)*b,factorial(j-1)),(2,j,2):F(a**(j-1)*c,factorial(j-1))})
    assert QE==mul(qs,E)
    base=add(one,{(1,0,0):F(d),(2,0,0):F(e)})
    qf={(0,0,4):F(d),(1,0,4):F(e)} # distinct fermion lambda2
    lhs=add(mul(E,base),mul(theta,add(mul(QE,base),mul(E,qf))))
    rhs=mul(E,add(base,mul(theta,add(qf,mul(qs,base)))))
    assert lhs==rhs
    assert mul(mul(theta,qf),mul(theta,qs))=={}
    p=add(one,{(1,1,0):F(d),(2,0,0):F(e)})
    v={(1,1,2):F(b),(2,1,2):F(c)}
    r=mul(v,inv_t(p))
    expected=add(v,{(2,2,2):F(-b*d)})
    assert r==expected
    assert mul(r,p)==add(v)
    count+=1
print(f"PASS {count} exact commuting powers, odd Leibniz and shared-mark quotient fixtures")
