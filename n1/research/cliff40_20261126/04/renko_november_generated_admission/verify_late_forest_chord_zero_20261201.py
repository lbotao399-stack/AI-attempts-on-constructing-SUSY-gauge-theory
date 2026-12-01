from fractions import Fraction as Q
from math import factorial
from itertools import product
from random import Random

# Exact Haar S^3 halftrace moments and alternating series at imaginary argument i*4.
mom=Q(1)
a=[]
for n in range(65):
    if n:
        mom*=Q(2*n-1,2*n+2)
    assert mom==Q(factorial(2*n),4**n*factorial(n)*factorial(n+1))
    a.append(Q(16**n,factorial(2*n))*mom)
assert sum((-1)**n*a[n] for n in range(5))==-Q(1,45)
for n in range(1,64):
    assert a[n+1]/a[n]==Q(4,(n+1)*(n+2))<1
for k in range(30):
    assert -a[2*k+5]+a[2*k+6]<=0
    assert sum((-1)**n*a[n] for n in range(2*k+7))<=-Q(1,45)

# Finite Hurwitz quaternion model: exact left/right permutation and halftrace.
# This is a finite algebra test, not the continuous Haar zero proof.
H=[]
for axis in range(4):
    for sign in (-2,2):
        x=[0]*4;x[axis]=sign;H.append(tuple(x))
H+=list(product((-1,1),repeat=4))
assert len(set(H))==24
def qmul(a,b):
    w,x,y,z=a;v,s,t,u=b
    raw=(w*v-x*s-y*t-z*u,w*s+x*v+y*u-z*t,w*t-x*u+y*v+z*s,w*u+x*t-y*s+z*v)
    assert all(a%2==0 for a in raw)
    return tuple(a//2 for a in raw)
for A,B in product(H,repeat=2):
    images=[qmul(qmul(A,g),B) for g in H]
    assert len(set(images))==24 and set(images)==set(H)
    assert sum(Q(x[0],2) for x in images)==0

# Exact weighted four-square and small-s energy stability.
r=Random(138274)
for _ in range(300):
    a,b,c,d=[Q(r.randint(-100,100),r.randint(1,10)) for i in range(4)]
    q=Q(r.randint(0,50),r.randint(1,10))
    defect=(3+q)*(q*(a*a+b*b+c*c)+d*d)-q*(a+b+c+d)**2
    assert defect==q*((a-b)**2+(a-c)**2+(b-c)**2)+(q*a-d)**2+(q*b-d)**2+(q*c-d)**2>=0
    p=Q(r.randint(1,10),r.randint(1,10))
    C=Q(r.randint(1,20),r.randint(1,10))
    S=d*d/C+Q(r.randint(0,20),5)
    E=S+p*(a*a+b*b+c*c)
    pX=p*(a+b+c+d)**2
    assert pX<=(3+p*C)*E
    s=Q(r.randint(0,9),10)/(3+p*C)
    assert E-s*pX>=0
# Exact rational q^3 witness.
x=Q(12,13);y=Q(5,13)
assert x*x+y*y==1
cos3=4*x**3-3*x
assert cos3==Q(828,2197)
assert Q(1,2)*(1-cos3)-3*(1-x)==Q(355,4394)>0

print("PASS 65 Catalan moment +63 ratio +30 alternating pair/tail +576 left/right root permutations +300 weighted energy +1 rational triple-angle witness")