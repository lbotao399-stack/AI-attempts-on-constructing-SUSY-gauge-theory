from fractions import Fraction as F
from math import factorial
from random import Random
rng=Random(182)
def pop(x):return bin(x).count("1")
def push(x,K):
    return [sum(a*row[j] for a,row in zip(x,K)) for j in range(len(K[0]))]
def mass(x):return sum(x)
def scale(x,k):return [v*k for v in x]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
for trial in range(40):
    rho=list(map(F,[rng.randrange(1,8) for _ in range(3)]))
    B=mass(rho); sigma=scale(rho,1/B); conversion=B
    for k in range(5):
        f=list(map(F,[rng.randrange(1,9) for _ in range(3)]))
        rs=[[F(rng.randrange(1,12)) for j in range(3)] for i in range(3)]
        K=[scale(row,1/mass(row)) for row in rs]
        native=push([a*b for a,b in zip(rho,f)],K)
        ratio=dot(sigma,f); conversion*=ratio
        sigma=scale(push([a*b for a,b in zip(sigma,f)],K),1/ratio)
        rho=native
        assert conversion==mass(rho) and sigma==scale(rho,1/mass(rho))
    terminal=[F(1),F(-1,16),F(2)]
    src=[F(-1,2),F(2),F(1)]
    assert dot(rho,terminal)==conversion*dot(sigma,terminal)>0
    assert dot(rho,src)/dot(rho,terminal)==dot(sigma,src)/dot(sigma,terminal)
print("PASS 40 exact W5 five-step positive-body vacuum factorizations")
def w(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            inversions=sum(pop(j&((1<<k)-1)) for k in range(4) if i&(1<<k))
            key=i|j;c[key]=c.get(key,0)+(-1)**inversions*x*y
    return c
def add(a,b):
    return {i:a.get(i,0)+b.get(i,0) for i in a.keys()|b.keys()}
def sc(a,s):return {i:x*s for i,x in a.items()}
def exp(a):
    power={0:F(1)}; acc=power
    for n in range(1,3):
        power=w(power,a);acc=add(acc,sc(power,F(1,factorial(n))))
    assert not w(power,a)
    return acc
def norm(a,h):return sum(abs(x)*h**pop(i) for i,x in a.items())
for trial in range(101):
    omega={i:F(rng.randint(-7,7),13) for i in range(1,16) if pop(i)==2}
    phi={15:F(rng.randint(-7,7),11)}
    h=F(trial+1,33)
    e0=exp(sc(omega,-1)); e1=exp(sc(add(omega,phi),-1))
    fac=w(e0,exp(sc(phi,-1)))
    assert add(e1,sc(fac,-1))=={i:0 for i in e1.keys()|fac.keys()}
    diff=abs(e1.get(15,0)-e0.get(15,0))
    # Finite series majorant is stronger than the claimed exponential bound.
    M,delta=norm(omega,h),norm(phi,h)
    assert diff<=h**-4*(1+M+M*M/2)*delta
print("PASS 101 exact oriented exterior-algebra terminal comparisons")
