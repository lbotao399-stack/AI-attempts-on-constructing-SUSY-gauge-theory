"""Independent rational matrix deletion-chain and high-grade tail guards."""
from fractions import Fraction as F
from itertools import product,combinations,permutations
from math import factorial
import random
v=F(2212,1000);k=F(12501,100000)
assert 1-6*k*(v+1/v)/2>F(1,1250)
a=F(1,100000)
assert 1-6*k*(v+1/v)/2-12*k*v*a>F(1,2000)
H=2000*(1+4/a)**3
q=F(1105,1106);J=200000
assert q*(F(2*(J+1)+1,2*J+1))**2<=F(1999,2000)
assert q**1105<=F(1,2)
Q0=2000*(2*J+1)**2*F(1,2**180)
assert Q0<F(1,10**30) and 16*7*H*Q0<F(1,2)
def exp_upper(x,n=40):return sum(x**i/factorial(i) for i in range(n+1))+x**(n+1)/factorial(n+1)/(1-x/F(n+2))
assert exp_upper(F(3,8)/F(473,1000))<F(221,100)
# independent noncommuting signed corner identities with grouped shell token.
def add(A,B):return tuple(a+b for a,b in zip(A,B))
def sub(A,B):return tuple(a-b for a,b in zip(A,B))
def neg(A):return tuple(-a for a in A)
def mul(A,B):
 a,b,c,d=A;e,f,g,h=B
 return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def inv(A):
 a,b,c,d=A;D=a*d-b*c;return(d/D,-b/D,-c/D,a/D)
I=(F(1),F(0),F(0),F(1));Z=(F(0),)*4
rng=random.Random(125);checks=0
for _ in range(30):
    Vs=[tuple(F(rng.randrange(-2,3),20) for i in range(4)) for t in range(5)]
    Vs[3]=add(Vs[3],Vs[4]);Vs=Vs[:4] # grouped shell token
    R={}
    for S in range(16):
        B=I
        for i in range(4):
            if (S>>i)&1:B=sub(B,Vs[i])
        R[S]=inv(B)
    for m in range(1,16):
        ids=[i for i in range(4) if (m>>i)&1]
        d=Z
        for s in range(16):
            if s&m==s:
                e=(-1)**(len(ids)-s.bit_count());d=add(d,R[s] if e==1 else neg(R[s]))
        p=Z
        for order in permutations(ids):
            S=m;A=R[S]
            for i in order:S^=1<<i;A=mul(mul(A,Vs[i]),R[S])
            p=add(p,A)
        assert p==d;checks+=1
# fixed floor positive conjunction: support property independent of finite labels.
ng=0
for vals in product([0,2,3,8],repeat=4):
    def f(m):
        xs=[vals[i] if m>>i&1 else 0 for i in range(4)]
        return int(sum(xs)>=7 and any(xs[:2]) and any(xs[2:]))
    for m in range(16):
        c=sum((-1)**(m.bit_count()-s.bit_count())*f(s) for s in range(16) if s&m==s)
        assert abs(c)<=2**m.bit_count()
        if c:assert f(m)
        ng+=1
print(f"PASS: exact dense tube/grade reserve; {checks} noncommuting corner-chain identities and {ng} both-clock conjunction supports")
