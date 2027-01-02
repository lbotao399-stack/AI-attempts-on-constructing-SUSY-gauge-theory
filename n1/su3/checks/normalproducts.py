"""Independent compact tests for the contact prescription, no continuum fitting."""
from collections import Counter
from itertools import product
import sympy as s

def power(p):
    x=Counter({0:1})
    for _ in range(2*p):
        y=Counter()
        for d,v in x.items():
            for a in (-1,0,1):
                y[d+a]+=v
        x=y
    return x
for p in range(1,32):
    c=power(p)
    assert c[2*p]==c[-2*p]==1 and max(c)==2*p
    assert sum(c.values())==9**p
    assert c[-2*p-1]==0
# Independent edge phases in two opposite square markers
def face(z,i,j,sign):
    a=tuple(sign*int(k==i) for k in range(4))
    b=tuple(sign*int(k==j) for k in range(4))
    return frozenset(tuple(q+u*x+v*y for q,x,y in zip(z,a,b))
                     for u,v in product(range(2),repeat=2))

for m in (11,19):
    for h,i,j in [(0,1,2),(3,1,2),(2,3,1)]:
        faces=[face(tuple(16*c+sign*m*int(k==h) for k,c in enumerate((1,2,3,4))),
                      i,j,sign) for sign in (-1,1)]
        assert not faces[0]&faces[1]
        assert tuple(sum(v[k] for f in faces for v in f)//8 for k in range(4))==(16,32,48,64)
# Validation of the homogeneous Taylor projection with changed output.
P,Q=s.symbols('P Q')
X,Y=s.symbols('X Y')
def cut(f,h,x,y):
    return sum(c*x**a*y**b for (a,b),c in s.Poly(f,x,y).terms() if a+b<=h)
w=1+X+Y**2+2*X*Y**2+9*X**4+X**3*Y**2+Y**6+X**7
wl=w.subs({X:P+Q,Y:P-2*Q})
num=0
for k in range(4):
    mult=(P-3*Q)**k
    for h in range(k,8):
        wanted=cut(mult*wl,h,P,Q)
        for drop in range(h-k+2):
            base=cut(w,h-k-drop,X,Y)
            change=cut(w,h-k,X,Y)-base
            val=mult*(base+change).subs({X:P+Q,Y:P-2*Q})
            assert (wanted-val).expand()==0
            if drop==1 and h>k:
                assert (wanted-mult*base.subs({X:P+Q,Y:P-2*Q})).expand()!=0
            num+=1
# Twice the tops. Count odd, even, zero excess independently.
cnt=Counter()
for ws,s2,b,k,ja,jt,extra in product(range(4,17),[1,2],range(6,15),range(5),
                                    range(4),range(3),range(-3,5)):
    delta=ws+s2-b-2*k
    if delta<0 or delta%2:
        continue
    j=ja+delta//2
    h=ws+2*ja+extra+2*jt+s2
    assert b+2*j+2*k+extra+2*jt==h
    cnt['zero' if delta==0 else ('even' if delta%4==0 else 'odd')]+=1
print('31 marker powers, Taylor projections', num, 'twice-weight tests', dict(cnt))
