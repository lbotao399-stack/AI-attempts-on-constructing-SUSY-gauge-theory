from fractions import Fraction as F
from itertools import product
N=36
def coscoeff(num):
    return scale(add(z(num),z(-num)),F(1,2))
def sincoeff(num):
    return scale(mul(add(z(num),scale(z(-num),-1)),z(-18)),F(1,2))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,x):return tuple(t*x for t in a)
def rem(v):
    w=[F(x) for x in v]
    w+=([F(0)]*(24-len(w)))
    for k in range(len(w)-1,23,-1):
        # ζ^24=ζ^12−1
        w[k-12]+=w[k];w[k-24]-=w[k]
    return tuple(w[:24])
def z(n):return rem([0]*(n%72)+[1])
def mul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if x and y:out[i+j]+=x*y
    return rem(out)
def sumv(v):
    acc=rem([])
    for x in v:acc=add(acc,x)
    return acc
J=list(range(1,36,2)); sqrt3_half=sincoeff(12)
assert mul(sqrt3_half,sqrt3_half)==scale(z(0),F(3,4))
for j in J:
    g=j%6
    assert coscoeff(12*j)==scale(z(0),F(-1) if g==3 else F(1,2))
    assert sincoeff(12*j)==scale(sqrt3_half,{1:1,3:0,5:-1}[g])
    assert scale(add(sincoeff(13*j),scale(sincoeff(11*j),-1)),F(1,2))==mul(sincoeff(j),coscoeff(12*j))
    assert scale(add(coscoeff(13*j),scale(coscoeff(11*j),-1)),F(1,2))==scale(mul(sincoeff(j),sincoeff(12*j)),-1)
assert sum(j%6==3 for j in J)==6
for mk in (coscoeff,sincoeff): # exact parity basis orthogonality
    for i,j in [(1,1),(1,3),(3,35),(35,35)]:
        g=sumv(mul(mk(i*d),mk(j*d)) for d in range(N))
        assert g==scale(z(0),18*(i==j))
# Exact AP raw parity control, inclusive parity at midpoint.
F1=[F((i+1)*(i-4),7) for i in range(18)]+[F(0)]
F1+=[-F1[N-i] for i in range(19,N)]
F2=[F(0)]+[F(i*i-6,11) for i in range(1,19)]
F2+=[F2[N-i] for i in range(19,N)]
for data,ev in ((F1,coscoeff),(F2,sincoeff)):
    coeff=[scale(sumv(scale(ev(n*d),data[d]) for d in range(N)),F(2,N)) for n in J]
    for d in (11,12,13):
        assert sumv(mul(c,ev(n*d)) for c,n in zip(coeff,J))==scale(z(0),data[d])
print('PASS exact Q(zeta72), native grouped symbols, mass-agnostic raw t11/12/13 stencil')
