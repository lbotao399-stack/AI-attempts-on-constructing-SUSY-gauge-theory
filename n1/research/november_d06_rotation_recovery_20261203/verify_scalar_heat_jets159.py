from fractions import Fraction as F
from math import comb
from pathlib import Path
from hashlib import sha1
import sys

def blob(p):
    b=p.read_bytes()
    return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
d=Path(sys.argv[1]); r158=Path(sys.argv[2])
pins={"clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
      "marked_angular_flux150.md":"8c78149b5bbf8e5ce6f5f93d73200871c4cb854d",
      "mask_gap154.md":"199289fca28db4431575d9f1cfdf02c29449ab5c",
      "relative_dense_heat157.md":"c20b65dc98efb3ad37268d173e7770dd4aedcece"}
for p,s in pins.items(): assert blob(d/p)==s,(p,blob(d/p),s)
assert blob(r158/"marked_dense_heat158.md")=="763fe51e01fb6c4ea224ed80f4043d8e5da43711"

e14=Path(sys.argv[3])
assert blob(e14)=="462b4711270059d7808c88b347427b1d3e8f439e"

interps=0
for n in range(2,61):
    w=[-sum((F(1,j) for j in range(1,n)),F(0))]+[F((-1)**(j-1)*comb(n-1,j),j) for j in range(1,n)]
    for m in range(n):
        assert sum(w[j]*j**m for j in range(n))==(m==1)
        interps+=1
for gamma,l,n,tau,delta in [(F(9,10),F(39,40),2,F(3,20),F(1,20)),(F(49,120),F(131,120),50,F(41,30),F(1,6000))]:
    assert 2*(l-gamma)==tau
    alpha=min(gamma-F(2,5),F(22,5)-4*l)
    assert ((n-1)*alpha-F(2,5))/n == delta and delta>0

second=0
from math import factorial
for n in range(3,101):
    # Differentiate the Lagrange cardinal polynomials symbolically at zero.
    forder=2
    weights=[]
    for j in range(n):
        c=[F(1),F(0),F(0)]
        for other in range(n):
            if j!=other:
                c=[(-other*c[i]+(c[i-1] if i else 0))/(j-other) for i in range(3)]
        weights.append(2*c[2])
    for m in range(n):
        assert sum(weights[j]*j**m for j in range(n))==(factorial(2) if m==2 else 0)
        second+=1
assert ((100-2)*F(1,120)-2*F(2,5))/100 == F(1,6000)

moments=0
# Exact cyclic phase crosschecks in Q[g]/(g^m-1), valid for arbitrary mth roots.
for m in range(4,13):
    for p in range(m):
        for k in range(m):
            direct=[0]*m
            lag=[0]*m
            for x in range(m):
                for y in range(m):
                    val=(x*x+3*y+2*x*y)%13-5
                    direct[(-(p+k)*x+p*y)%m]+=val
                    h=(y-x)%m
                    lag[(-k*x+p*h)%m]+=val
            assert direct==lag
            # Compare central q=p+k/2 using generator of order 2m.
            central=[0]*(2*m)
            for h in range(m):
                for x in range(m):
                    y=(x+h)%m
                    val=(x*x+3*y+2*x*y)%13-5
                    central[((2*p+k)*h-k*h-2*k*x)%(2*m)]+=val
            assert all(central[2*z]==direct[z] and central[2*z+1]==0 for z in range(m))
            moments+=1
print("6 source pins;",interps,"first and",second,"second exact interpolation moments;",moments,"cyclic shifted Fourier identities; 3 exponent budgets.")
