"""Exact native stencil, cyclic thermal and off-spine tests; not ensemble samples."""
from fractions import Fraction as F
from itertools import product, permutations
from random import Random
from math import factorial
import sympy as sy

rng=Random(126)
def rot():
    p=rng.choice(list(permutations(range(3))))
    parity=(-1)**sum(i<j and p[i]>p[j] for i,j in product(range(3),repeat=2))
    a,b=[rng.choice([-1,1]) for _ in range(2)]; sig=(a,b,a*b*parity)
    return tuple(tuple(sig[i]*int(p[i]==j) for j in range(3)) for i in range(3))
def tr(g):return tuple(zip(*g))
def displace(x,j,d,N):
    y=list(x); y[j]+=d; sign=(-1)**(y[j]//N[j]%2);y[j]%=N[j];return tuple(y),sign
def reflect(x,j,o,N):
    y=list(x);y[j]=2*o-x[j];sign=(-1)**(y[j]//N[j]%2);y[j]%=N[j];return tuple(y),sign
def act(g,v):return tuple(sum(a*b for a,b in zip(row,v)) for row in g)
def signed(f,fac):return tuple(fac*a for a in f)
def diff(f,h):return tuple(a-b for a,b in zip(f,h))
def source_tests():
    N=(4,4,2,2);sites=list(product(*(range(n) for n in N)))
    U={(x,j):rot() for x in sites for j in range(2)} # immutable s,tau read
    v={x:tuple(rng.randrange(-9,10) for _ in range(3)) for x in sites}
    def sh(U,f,j,d):
        a={}
        for x in sites:
            y,sg=displace(x,j,d,N); g=U[x,j] if d==1 else tr(U[y,j])
            a[x]=signed(act(g,f[y]),sg)
        return a
    count=0
    for r,o,xs,xt in product((2,3),(0,1),(0,3),(0,3)):
        M={x:int(x[0]==xs and x[1]==xt and x[r]==o) for x in sites}
        W={(x,j):U[reflect(x,r,o,N)[0],j] for x in sites for j in range(2)}
        def rho(f):return {x:signed(f[reflect(x,r,o,N)[0]],reflect(x,r,o,N)[1]) for x in sites}
        def V(U,f):
            a=sh(U,{x:signed(f[x],M[x]) for x in sites},0,-1);b=sh(U,f,0,1)
            return {x:diff(a[x],signed(b[x],M[x])) for x in sites}
        for d,order in product((-1,1),(0,1)):
            def K(U,f):return sh(U,V(U,f),1,d) if order else V(U,sh(U,f,1,d))
            g=K(U,v);assert rho(g)==K(W,rho(v))
            assert any(any(y) for y in g.values())
            assert all(not any(y) for x,y in g.items() if x[r]!=o)
            count+=1
    return count
# Genuine charge and gamma5 OS action in the independent Wilson spin factor.
I=sy.I;z=sy.zeros(2); E=sy.eye(4)
tau=sy.diag(1,1,-1,-1);p=[sy.Matrix([[0,1],[1,0]]),sy.Matrix([[0,-I],[I,0]]),sy.diag(1,-1)]
gs=[z.row_join(I*a).col_join((-I*a).row_join(z)) for a in p];g5=gs[0]*gs[1]*gs[2]*tau
e=sy.Matrix([[0,1],[-1,0]]);ch=z.row_join(e).col_join(e.row_join(z))
for r in gs:
    pin=g5*r;assert pin*tau==tau*pin
    B=-ch*r
    assert -B.T*ch.conjugate()*B==ch
    for sgn in (-1,1):
        proj=(E+sgn*tau)/2;assert pin*proj==proj*pin

def cyc(q,N,c0):
    a=[c0]+[q**(n-1)+q**(N-1-n) for n in range(1,N)]
    cp=sum((-1)**n*v for n,v in enumerate(a));a[0]-=cp
    # Multiply symbol by Dq(X)*(1+q)^2; 4-X = 2+z+z^-1.
    rhs=(1-q**N)*(1-q*q)
    for n in range(N):
        assert (1+q)**2*((1+q*q)*a[n]-q*(a[(n+1)%N]+a[(n-1)%N]))==rhs*(2*(n==0)+(n==1)+(n==N-1))
def ker(q,x,N):
    if q==1:return 2*N if x==0 else F(0)
    return (1-q**N)*(1-q*q)*(4-x)/(((1-q)**2+q*x)*(1+q)**2)
def traces():
    ntests=0
    for N in (12,24,36):
        lam=list(map(F,(1,2,2,4)));Z=sum(a**N for a in lam)
        A=[[3,1,2,-1],[1,-3,5,1],[2,5,4,3],[-1,1,3,2]]
        avg=sum(lam[i]**N*A[i][i] for i in range(4))/Z
        for i in range(4):A[i][i]-=avg
        def rho(n):return sum(lam[i]**(N-n)*lam[j]**n*A[i][j]**2 for i,j in product(range(4),repeat=2))/Z
        cv=[F(23,7)+rho(0)]+[rho(n) for n in range(1,N)]  # actual distinct occupation + arbitrary contact
        base=sum((-1)**n*v for n,v in enumerate(cv))
        for x,phase in [(0,[1]),(1,[1,F(1,2),F(-1,2),-1,F(-1,2),F(1,2)]),(2,[1,0,-1,0]),(3,[1,F(-1,2),F(-1,2)]),(4,[1,-1])]:
            raw=sum(v*phase[n%len(phase)] for n,v in enumerate(cv))-base
            vint=F(0)
            for i,j in product(range(4),repeat=2):
                a,b=lam[i],lam[j]
                if a<b:continue
                q=b/a;w=a**N*q*A[i][j]**2/Z*(F(1,2) if a==b else 1)
                vint+=w*ker(q,x,N)
            assert raw==vint and vint>=0;ntests+=1
    return ntests
groups=0
for N,q,c in product(range(4,50,2),(F(0),F(1,7),F(2,3),F(97,100),F(99999,100000),F(1)),(F(-37,9),F(112,3))):
    cyc(q,N,c);groups+=1
rat=0
for N,q,x,y in product((8,32),(F(0),F(1,4),F(3,4),F(127,128)),[F(i,17) for i in range(1,69)],(F(1),F(2),F(3))):
    k=ker(q,x,N);h=ker(q,y,N)
    assert x*k<=16*h and (1-q)**2*k<=16*h
    rat+=1
# 2.2 log(10/7)>3/4: e^(15/44)<10/7 by explicit geometric Taylor tail.
z=F(15,44); assert sum(z**j/F(factorial(j)) for j in range(10))+z**10/F(factorial(10))/(1-z/11)<F(10,7)
print(f'PASS {source_tests()} exact original AP adjoint-link ordered r/t-reflection and single-slice stencils, six Pin/projector guards; {groups} all-bin cyclic-ring differences with signed contacts; {traces()} noncommuting finite thermal reads including tied and returned arcs; {rat} rational two-hard-node ratio guards, cofinal tail rate.')
