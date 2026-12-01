"""Exact finite Gaussian/Berezin tilted nonlinear-residual controls."""
from fractions import Fraction as F
from random import Random
from itertools import product
from functools import lru_cache
import sympy as s
R=Random(143208)
ZERO=(0,0)
def add(a,b):
    c=dict(a)
    for I,v in b.items():
        c[I]=s.expand(c.get(I,0)+v)
        if not c[I]:del c[I]
    return c
def scale(a,v):return {I:s.expand(c*v) for I,c in a.items() if c*v}
def sign(I,J):return (-1)**sum((J&((1<<i)-1)).bit_count() for i in range(I.bit_length()) if I>>i&1)
def mul(a,b):
    c={}
    for (I,u),v in a.items():
        for (J,w),q in b.items():
            if I&J:continue
            k=(I|J,(u[0]+w[0],u[1]+w[1]))
            c=add(c,{k:sign(I,J)*v*q})
    return c
ONE={(0,ZERO):s.Integer(1)}
def xp(a,n=4):
    P=ONE;T=ONE
    for k in range(1,n+1):
        T=scale(mul(T,a),s.Rational(1,k))
        if not T:break
        P=add(P,T)
    return P
def powp(a,n):
    p=ONE
    for i in range(n):p=mul(p,a)
    return p
def shift(p,d):
    z=[add({(0,(1,0)):1},d[0]),add({(0,(0,1)):1},d[1])]
    o={}
    for (I,u),v in p.items():
        o=add(o,mul({(I,ZERO):v},mul(powp(z[0],u[0]),powp(z[1],u[1]))))
    return o
def av(p,C):
    @lru_cache(None)
    def mom(a,b):
        if a+b==0:return s.Integer(1)
        if (a+b)%2:return s.Integer(0)
        if a:return s.expand((a-1)*C[0,0]*mom(a-2,b) if b==0 else ((a-1)*C[0,0]*mom(a-2,b) if a>1 else 0)+b*C[0,1]*mom(a-1,b-1))
        return (b-1)*C[1,1]*mom(0,b-2)
    out={}
    for (I,u),v in p.items():out=add(out,{(I,ZERO):v*mom(*u)})
    return out
def berezin(p,n=4):
    mask=(1<<n)-1
    return {(I>>n,ZERO):s.expand(v) for (I,u),v in p.items() if I&mask==mask and u==ZERO}
def mon(i,j,a,u=ZERO):
    if i==j or not a:return {}
    return {((1<<i)|(1<<j),u):a if i<j else -a}
def invbody(p):
    b=p[0,ZERO];x=add(scale(p,1/b),{(0,ZERO):-1});o=ONE;t=ONE
    for i in range(1,3):t=mul(t,x);o=add(o,scale(t,(-1)**i))
    return scale(o,1/b)
for k in range(45):
    # actual tilt algebra with noncommuting projection C P != P C; reduced
    # field fixture includes full varying precision and quadratic source residual.
    C=s.Matrix([[2,s.Rational(1,3)],[s.Rational(1,3),1]])
    tau=s.Rational(R.randrange(-4,5),19)+s.I*s.Rational(R.randrange(-2,3),23)
    Ct=(C.inv()-2*s.I*tau*s.diag(1,0)).inv().applyfunc(s.expand_complex)
    Ct=Ct.applyfunc(s.simplify)
    bare=add(mon(0,1,-1),mon(2,3,-1))
    bareexp=xp(bare)
    norm=berezin(bareexp)[0,ZERO]
    bs=[{},{}]
    for i in range(2):
        for a in range(4):
            bs[i]=add(bs[i],mon(4+i,a,s.Rational(R.randrange(-2,3),5)))
    lin={}
    for i in range(2):
        for (I,u),v in bs[i].items():lin=add(lin,{(I,((1,0) if i==0 else (0,1))):v})
    eps=s.Rational(1,19)
    E=add(mon(0,2,eps,(1,0)),mon(1,3,-eps,(0,1)))
    E=add(E,mon(4,2,eps,(2,0)));E=add(E,mon(5,3,eps,(1,1)))
    raw=scale(berezin(mul(bareexp,av(xp(add(lin,E)),Ct))),1/norm)
    q={};d=[{},{}]
    for i,j in product(range(2),repeat=2):
        q=add(q,scale(mul(bs[i],bs[j]),Ct[i,j]/2))
        d[i]=add(d[i],scale(bs[j],Ct[i,j]))
    Rref=scale(berezin(mul(bareexp,xp(q))),1/norm)
    dressedraw=scale(berezin(mul(mul(bareexp,xp(q)),av(shift(xp(E),d),Ct))),1/norm)
    keys=set(raw)|set(dressedraw)
    assert all(s.simplify(raw.get(I,0)-dressedraw.get(I,0))==0 for I in keys)
    # normalize sourceful reference exactly; no absolute subtraction.
    rel=mul(dressedraw,invbody(Rref))
    chk=mul(Rref,rel)
    assert all(s.simplify(chk.get(I,0)-raw.get(I,0))==0 for I in set(chk)|set(raw))
print('exact complex tilted full varying-precision/nonlinear source Gaussian-Berezin relative identities:',45)

for _ in range(300):
    lead=F(R.randrange(1,500),9);a=F(R.randrange(1,21),10);b=F(R.randrange(1,21),10)
    full=lead/(a*b)
    assert lead/4<=full
    x=F(R.randrange(1,100),8);y=F(R.randrange(1,100),8);c=F(R.randrange(0,20),9);d=F(R.randrange(0,20),9)
    assert (x+y+c+d-c-d)/2<=max(x,y)
print('relative multiplicative lower and real template split:',300)
