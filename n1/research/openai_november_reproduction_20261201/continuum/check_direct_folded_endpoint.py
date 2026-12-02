"""Exact synthetic folded checks; no native endpoint measurement."""
from fractions import Fraction as F
from random import Random
g=Random(4215)
count=0
for _ in range(1024):
    spin=(1,-1,1,-1,1,-1)
    wt=[F(g.randrange(1,17),13) for s in spin]
    k=[F(g.randrange(7,23),7)*s for s in spin]
    e=[F(g.randrange(-12,13),11) for s in spin]
    b=[F(g.randrange(-12,13),17) for s in spin]
    u=[a+c for a,c in zip(e,b)]
    def dot(x,y): return sum(a*c*z for a,c,z in zip(x,y,wt))
    def ks(x): return [a*c for a,c in zip(k,x)]
    def d(x): return dot(x,ks(x))
    G=dot(u,u); E=dot(e,e); B=dot(b,b); M=dot(u,b)
    w=[G*a-d(u)*c for a,c in zip(ks(u),u)]
    v=[G*a-M*c for a,c in zip(b,u)]
    assert dot(w,u)==0
    assert 2*dot(u,ks(b))==d(u)+d(b)-d(e)
    endpoint=((E-B)*d(u)+G*(d(b)-d(e)))/2
    assert endpoint==dot(w,b)==-dot(w,e)==dot(u,ks(v))
    assert 4*endpoint==d([a+c for a,c in zip(u,v)])-d([a-c for a,c in zip(u,v)])
    count+=4
print(f"{count} exact source, sign and clock identities passed")
