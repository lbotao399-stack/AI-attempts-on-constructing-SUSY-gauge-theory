"""Exact truncated rational quaternion formal paths and one-Mayer weak grades.
Tracks physical log degree w separately from weak g power and profile jet v.
Not an actual selected physical field or finite-difference fit.
"""
from fractions import Fraction as F
from math import factorial
from itertools import product
import random
rng=random.Random(20270102)
GMAX=7; VMAX=6; WMAX=7

def const(c):
    return {(0,0,0):F(c)} if c else {}
def add(a,b):
    out=dict(a)
    for k,v in b.items():
        out[k]=out.get(k,F(0))+v
        if not out[k]:out.pop(k)
    return out
def scale(a,c):
    return {k:v*c for k,v in a.items() if c and v}
def neg(a):return scale(a,-1)
def mul(a,b):
    c={}
    for (g,v,w),x in a.items():
        for (g1,v1,w1),y in b.items():
            k=(g+g1,v+v1,w+w1)
            if k[0]>GMAX or k[1]>VMAX or k[2]>WMAX:continue
            z=c.get(k,F(0))+x*y
            if z:c[k]=z
            elif k in c:del c[k]
    return c
def sum_p(xs):
    out={}
    for x in xs:out=add(out,x)
    return out
def prod_p(xs):
    out=const(1)
    for x in xs:out=mul(out,x)
    return out
def shift_g(a,d):
    out={}
    for (g,v,w),c in a.items():
        k=(g+d,v,w)
        assert k[0]>=0
        if k[0]<=GMAX:out[k]=c
    return out
def clear_w(a):
    return sum_p([{(g,v,0):c} for (g,v,w),c in a.items()])
def physdeg(a,w):
    return {k:c for k,c in a.items() if k[2]==w}
def min_g(a):
    return min((k[0] for k in a),default=100)
def exp_mayer(a):
    x=const(1);out={}
    for j in range(1,GMAX+1):
        x=mul(x,a)
        out=add(out,scale(x,F(1,factorial(j))))
    return out

one=(const(1),{},{},{})
def qmul(q,p):
    a,b,c,d=q;e,f,g,h=p
    return (sum_p([mul(a,e),neg(mul(b,f)),neg(mul(c,g)),neg(mul(d,h))]),
            sum_p([mul(a,f),mul(b,e),mul(c,h),neg(mul(d,g))]),
            sum_p([mul(a,g),neg(mul(b,h)),mul(c,e),mul(d,f)]),
            sum_p([mul(a,h),mul(b,g),neg(mul(c,f)),mul(d,e)]))
def qinv(q):return q[0],neg(q[1]),neg(q[2]),neg(q[3])
def qprod(xs):
    out=one
    for x in xs:out=qmul(out,x)
    return out
def exp_log(axis,coeffs):
    # u=a*g*w + b*g*v*w + c*g²*v²*w. Every normalized output
    # argument derivative retains >= one weak g, even v order2+.
    a,b,c=coeffs
    u={(1,0,1):F(a),(1,1,1):F(b),(2,2,1):F(c)}
    u={k:v for k,v in u.items() if v}
    powu=const(1);co=const(1);si={}
    for j in range(1,GMAX+1):
        powu=mul(powu,u)
        if j%2:si=add(si,scale(powu,F((-1)**((j-1)//2),factorial(j))))
        else:co=add(co,scale(powu,F((-1)**(j//2),factorial(j))))
    q=[{}, {}, {}, {}];q[0]=co;q[axis+1]=si
    return tuple(q)
def edge():
    return exp_log(rng.randrange(3),[rng.randrange(-2,3) for _ in range(3)])
def curvature():
    route=[edge(),edge()]
    loop=[edge() for _ in range(4)]
    based=qprod(route+loop+[qinv(x) for x in reversed(route)])
    # Actual skew curvature components are proportional to the
    # imaginary quaternion vector; the common normalization
    # is immaterial to grading, choose literal twice component.
    k=tuple(scale(a,2) for a in based[1:])
    assert all(min_g(a)>=1 and all(key[2]>=1 for key in a) for a in k)
    return k

def eps(t):
    if len(set(t))<3:return 0
    return (-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))
def record(d):
    K=[curvature() for _ in range(d)]
    if d==2:
        return sum_p([mul(K[0][i],K[1][i]) for i in range(3)])
    if d==3:
        return sum_p([scale(prod_p(K[j][a[j]] for j in range(3)),eps(a))
                      for a in product(range(3),repeat=3) if eps(a)])
    return sum_p([prod_p([K[0][i],K[1][i],K[2][j],K[3][j]])
                  for i,j in product(range(3),repeat=2)])

# Outer profile derivative can cost order zero in weak grading.
profile={(0,0,0):F(1,2),(0,1,0):F(1,3),(0,2,0):F(-1,7)}
wrong_square=0
count=0
for d in (2,3,4):
    for trial in range(5):
        C=record(d)
        assert all(k[2]>=d and k[0]>=d for k in C)
        prefshift=0 if d==2 else -2
        E=neg(mul(profile,shift_g(clear_w(C),prefshift)))
        E1={} if d!=3 else neg(mul(profile,shift_g(clear_w(physdeg(C,3)),-2)))
        E2=neg(mul(profile,shift_g(clear_w(physdeg(C,2 if d==2 else 4)),prefshift)))
        assert min_g(E1)>=1 and min_g(E2)>=2
        assert min_g(add(E,neg(add(E1,E2))))>=3
        grade2=add(E2,scale(mul(E1,E1),F(1,2)))
        rem=add(exp_mayer(E),neg(add(E1,grade2)))
        assert min_g(rem)>=3
        if d==3:
            raw=shift_g(clear_w(physdeg(C,3)),-2)
            wrong=add(E2,scale(mul(profile,mul(raw,raw)),F(1,2)))
            wrong_rem=add(exp_mayer(E),neg(add(E1,wrong)))
            wrong_square+=int(min_g(wrong_rem)==2)
        count+=1
assert wrong_square>0
print('PASS',count,'exact rational ordered based-curvature formal records;',
      'all profile jet orders<=6, physical log degree tracked independently;',
      wrong_square,'C3 witnesses against replacing chi_out^2 by chi_out.')
