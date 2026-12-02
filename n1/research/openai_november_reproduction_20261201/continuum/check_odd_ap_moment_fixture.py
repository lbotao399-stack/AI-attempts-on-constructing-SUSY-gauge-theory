"""Exact checks of weighted quadrature/no-error range and AP pair weights."""
from fractions import Fraction as F
from math import factorial

def plus(a,b):
    c=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a): c[i]+=x
    for i,x in enumerate(b): c[i]+=x
    return c

def scale(a,b): return [x*b for x in a]
def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def divide(a,b):
    a=a[:]; q=[F(0)]*max(0,(len(a)-len(b)+1))
    for i in range(len(a)-len(b),-1,-1):
        q[i]=a[-1]/b[-1]
        for j,y in enumerate(b): a[i+j]-=q[i]*y
        assert a.pop()==0
    return q,a

def integral(p): return sum((a/F(i+1) for i,a in enumerate(p)), F(0))
count=0
ps=[[F(1)], [F(-1),F(2)]]
slope=[F(-1),F(2)]
edge=[F(1)]
for _ in range(10): edge=mul(edge,[F(1),F(-1)])
for m in range(2,33):
    ps.append(plus(scale(mul(slope, ps[-1]),F(2*m-1,m)),
                   scale(ps[-2],-F(m-1,m))))
    p=ps[-1]
    for a in range(m):
        assert integral([F(0)]*a+p)==0
        count+=1
    for d in range(max(0,2*m-10)):
        f=[F(0)]*d+edge
        q,r=divide(f,p)
        assert len(q)<=m
        expected=F(factorial(10)*factorial(d),factorial(d+11))
        assert integral(r)==integral(f)==expected
        count+=1
for n in (12,21,36,59):
    # Rational weights for a genuinely positive AP pair family.
    xs=[F(1,3),F(3,5),F(6,7)]; w=[F(1,5),F(2,5),F(2,5)]
    apows=[v/(1+x**n) for v,x in zip(w,xs)]
    assert sum(a*(1+x**n) for a,x in zip(apows,xs))==1
    for d in range(n+1):
        entries=sum(a*(1+x**n)*(x**d+x**(n-d)) for a,x in zip(apows,xs))
        assert entries==sum(v*(x**d+x**(n-d)) for v,x in zip(w,xs))
        count+=1
print(f"{count} exact weighted quadrature and AP trace checks passed")
