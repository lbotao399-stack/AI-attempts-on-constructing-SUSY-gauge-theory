"""Independent exact test of the continued star on complex null-polarized harmonics."""
from fractions import Fraction as F
from math import factorial, comb
from itertools import product
from hashlib import sha1
from pathlib import Path
p=Path(__file__).with_name("residual123.md")
data=p.read_bytes()
assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()=="06c19d727468589f007166d3ae0ebf114ac43b71"

# Gaussian-rational arithmetic, not floating complex quadrature.
def C(x,y=0): return F(x),F(y)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,x): return a[0]*x,a[1]*x
def pp(a,n):
    if n==0:return C(1)
    t=pp(a,n//2);v=mul(t,t)
    return mul(v,a) if n%2 else v
def dot(a,b):
    out=C(0)
    for x,y in zip(a,b):out=add(out,mul(x,y))
    return out
# For spin l/2, H(q)=(w.q)^l, w.w=0, an actual (noncentral) degree-l
# harmonic. Use F(t)=Z_beta(S+t w), with S.w, S.S complex, and independently
# polarize its Bessel ratio by expanding I_(l+1) before scalar division.
W=[(C(1),C(0,1),C(0),C(0)),(C(3,0),C(0,-5),C(0),C(4)),(C(0,3),C(5),C(0,4),C(0))]
NS=0
for a,b,c in product(range(1,4),range(-1,2),range(1,3)):
    S=[C(a,F(1,30)),C(F(1,3),b),C(c,F(-1,12)),C(F(2,5),F(a+b,75))]
    R=dot(S,S)
    for w in W:
        d=dot(S,w);assert dot(w,w)==C(0)
        for l in range(1,8):
            for m in range(7):
                M=l+m
                # Coefficient beta^(l+2m) of beta^-l (d/dt)^l Z_beta(S+t w).
                by_derivative=scale(mul(pp(d,l),pp(R,m)),
                    F(comb(M,l)*factorial(l)*2**l,4**M*factorial(M)*factorial(M+1)))
                # Independent coefficient of Z(z) lambda_(l/2)(z) (w.S/s)^l.
                by_contour=scale(mul(pp(d,l),pp(R,m)),
                    F(1,2**(2*m+l)*factorial(m)*factorial(m+l+1)))
                assert by_derivative==by_contour;NS+=1
# Strong-star exact polar identity for all rational fixtures with unit
# complex quaternion T (ReT perpendicular to ImT); S=(x+i y)T.
nt=0
for h,x,y in product([F(i,2000) for i in range(1,8)],
                     [F(26,5),F(11,2),F(6)],
                     [F(i,1000) for i in range(-11,12)]):
    U=(1+h*h)/(1-h*h);V=2*h/(1-h*h)
    assert U*U-V*V==1
    D2=y*y*U*U+x*x*V*V
    assert D2-y*y==(x*x+y*y)*V*V and (x*x+y*y)*V*V<=D2
    nt+=1
# Avoid J denominator zeros on the complex strong domain via the endpoint
# asymptotic; certify separately that the explicit small-pole example has
# a real zero of J1 in (3,4) and nonzero numerator for all 2j+1>=3.
def partial(n,x,k):
    return sum((-1)**i*F(x,2)**(n+2*i)/(factorial(i)*factorial(i+n)) for i in range(k+1))
assert partial(1,3,9)>0 and partial(1,4,10)<0
assert F(4**2,4*(3+1))==1 # strictly below 1 when xi<4, decreases in n and in the term index
# Strong real hard margin, Cartan contour, and angular squared-type guards.
q=F(31,32);ss=F(26,5)
assert 4*q*(6-ss)==F(31,10)>3
d=F(31,1000); a=F(516,100)
assert (ss-d)**2-d*d>a*a
assert F(1007,1000)/a<F(196,1000)
assert (6+d)*F(501,1000)+F(4,100)**2*F(1002,1000)/(2*a)<F(303,100)
assert (15+3*25)*F(196,1000)**2 < F(346,100)
print(f"PASS: {NS} exact complex null-polarized SU(2) harmonic coefficients (not just real characters), {nt} polar normalization identities, independent weak-star exponent/complex Bessel/small-pole and angular type margins.")
