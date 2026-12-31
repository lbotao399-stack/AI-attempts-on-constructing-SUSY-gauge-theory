from fractions import Fraction as F
from itertools import product
from random import Random

rng=Random(138)
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def tr(a): return sum(a[i][i] for i in range(len(a)))
def trans(a): return list(map(list,zip(*a)))
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def sc(c,a): return [[c*x for x in r] for r in a]
def sub(a,b): return add(a,sc(-1,b))
def mul(a,b): return [[sum(x*y for x,y in zip(r,s)) for s in zip(*b)] for r in a]
def frob2(a): return sum(x*x for r in a for x in r)
def kron(a,b): return [[x*y for x in r for y in s] for r in a for s in b]
def inv(a):
    n=len(a); z=[r+s for r,s in zip(a,eye(n))]
    for i in range(n):
        j=next(j for j in range(i,n) if z[j][i]); z[i],z[j]=z[j],z[i]
        z[i]=[v/z[i][i] for v in z[i]]
        for j in range(n):
            if i!=j:
                c=z[j][i]; z[j]=[v-c*w for v,w in zip(z[j],z[i])]
    return [r[n:] for r in z]
def rot(axis,t):
    c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
    a=eye(3); i=(axis+1)%3; j=(axis+2)%3
    a[i][i]=a[j][j]=c; a[i][j]=-s;a[j][i]=s
    return a
def partial(a):
    n=len(a)//3
    return [[sum(a[3*i+c][3*j+c] for c in range(3)) for j in range(n)] for i in range(n)]

I=eye(3); n1=n2=n3=n4=0
for _ in range(500):
    O=I
    for k in range(rng.randrange(9)):
        O=mul(O,rot(rng.randrange(3),F(rng.randrange(-5,6),7)))
    assert mul(trans(O),O)==I
    assert tr(sub(O,I))==-frob2(sub(O,I))/2
    n1+=1
# raw path averages include weights, transposes, and common fixed seam signs.
for _ in range(150):
    terms=[]
    for i in range(3):
        O=rot(rng.randrange(3),F(rng.randrange(-3,4),5))
        for j in range(3):
            P=rot(rng.randrange(3),F(rng.randrange(-3,4),7))
            sigma=(-1)**(i+j)
            terms.append((F(sigma,9),mul(trans(O),P)))
    D=sc(0,I)
    rhs=F(0)
    for c,O in terms:
        D=add(D,sc(c,sub(O,I)));rhs-=c*frob2(sub(O,I))/2
    assert tr(D)==rhs
    n2+=1
# Two-site spin-surrogate matrix: flat factor color I, actual noncommuting
# defect made of spin/site matrices times real link differences.
for _ in range(80):
    A=[[F(4),F(1,5)],[F(-2,5),F(5)]]
    M0=kron(A,I);R0=inv(M0); D=sc(0,eye(6))
    for k in range(3):
        B=[[F(rng.randrange(-4,5),20) for j in range(2)] for i in range(2)]
        O=rot(k,F(rng.randrange(-3,4),7))
        D=add(D,kron(B,sub(O,I)))
    R=inv(add(M0,D))
    left=sub(R,R0); right=add(sc(-1,mul(mul(R0,D),R0)),mul(mul(mul(mul(R0,D),R),D),R0))
    assert left==right
    linear=mul(mul(R0,D),R0)
    assert partial(linear)==mul(mul(inv(A),partial(D)),inv(A))
    n3+=1
# exact metric reserve and symmetric two-defect inequality with torus cells
for N in range(2,15):
    dd=lambda i,j:min((i-j)%N,(j-i)%N)
    e=[F((i%5)+1,5) for i in range(N)]; q=F(4,9); sq=F(2,3)
    for y in range(N):
        l=r=F(0)
        for i,j in product(range(N),repeat=2):
            a,b,d=dd(y,i),dd(y,j),dd(i,j);s=a+b+d
            w=q**s; assert w<=q**a*sq**d
            l+=w*e[i]*e[j];r+=w*e[i]**2
            n4+=1
        assert l<=r
print(n1,n2,n3,n4, "exact controls PASS (fixtures not actual-law simulation)")
