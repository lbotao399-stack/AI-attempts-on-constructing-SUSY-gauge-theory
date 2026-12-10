"""Exact checks for actual weighted two-cut algebra, real plaquette shift and
Cauchy radius/factorial prices (finite fixtures, not native ensemble proof)."""
import itertools, math
from fractions import Fraction as F
import sympy as s
I=s.I
Id=s.eye(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[-I*m for m in sig]
def su2(a,b,axis):return a*Id+b*G[axis]
def real_u(q,axis):
    return su2((1-q*q)/(1+q*q),2*q/(1+q*q),axis)
U0=[su2(s.Rational(3,5),s.Rational(4,5),i) for i in range(3)]
U0+=[su2(s.Rational(12,13),s.Rational(5,13),0)]
pl=0
small=[s.Rational(0),s.Rational(1,25),s.Rational(-1,31)]
for xs in itertools.product(small,repeat=4):
    for n in range(3):
        us=[U0[(j+n)%4] for j in range(4)]
        vs=[real_u(x,(j+2*n)%3)*u for j,(x,u) in enumerate(zip(xs,us))]
        orig=s.expand(s.trace(us[0]*us[1]*us[2].inv()*us[3].inv())/2)
        new=s.expand(s.trace(vs[0]*vs[1]*vs[2].inv()*vs[3].inv())/2)
        u=sum(abs(x)*4 for x in xs) # bounds total fundamental rotation angles
        # Verify |delta| <= C sqrt(Ip) u + C u² via exact squares.
        for a,b in [(orig,new),(new,orig)]:
            Ip=1-a
            assert Ip>=0
            r=max(0,abs(b-a)-2*u*u)
            assert r*r<=4*Ip*u*u
            pl+=1

# Generic finite positive full transfer with two charged intermediate components.
# W is scalar by gauge block, commutes J; P projects only at unmarked empty cut.
P=s.diag(1,1,0,0)
k=s.diag(2,3,2,3)
J=s.diag(s.Matrix([[3,1],[1,2]]),s.Matrix([[2,1],[0,3]]))
W=s.diag(5,5,7,7)
R=s.eye(4)+s.Rational(1,3)*s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
K=k*k; C=J*J.T; X=k*C*k
assert P*X==X*P and R*k==k*R and R*P!=P*R and J*W==W*J
wc=0
for n in range(4,12):
    a=s.trace(P*X**(n-1)*R*k*J*W*J.T*k*R)
    # Real W on marked site C; two separate KR insertions.
    b=s.trace(P*(C*K)**(n-2)*C*K*R*C*W*K*R)
    assert a==b
    for pos in range(n):
        assert s.trace(X**pos*P*X**(n-1-pos)*R*k*J*W*J.T*k*R)==a
        wc+=1
    bad=s.trace(P*X**(n-1)*R*P*k*J*W*J.T*k*R)
    assert bad!=a
    wc+=2

# Noncommuting product polar bound on exact complex SU2/SU2^C fixtures.
pc=0
for q in (s.Rational(101,100),s.Rational(21,20),s.Rational(19,20)):
    for a,b in itertools.product(range(3),repeat=2):
        x=(q+1/q)/2*Id+I*(q-1/q)/2*G[a]
        y=real_u(s.Rational(1,23),b)
        g=x*y*x
        assert s.expand(g.det())==1
        h=(g.conjugate().T*g).applyfunc(s.expand)
        Q=max(q,1/q)**4
        # singular bound ||g|| <= max(q,1/q)^2 via submultiplicativity, exact PSD control.
        M=(Q*Id-h).applyfunc(s.expand)
        assert M[0,0]>=0 and M[1,1]>=0 and s.expand(M.det())>=0
        pc+=1

powers=0
for n in range(1,13):
    for orders in itertools.product(range(1,5),repeat=3):
        h=sum(orders);r=F(n,17)
        left=math.prod(F(math.factorial(m),1)/(r*F(m,h))**m for m in orders)
        assert left<=(F(h,1)/r)**h
        for p in (F(1,10),F(2,9),F(7,13)):
            x=F(n,7); y=F(h,13)
            assert 2*x*y<=p*x*x+y*y/p
            powers+=1
print(f"exact {pl} quaternion plaquette real tilt controls, {wc} weighted two-cut Gauss checks, {pc} complex polar spectral bounds, {powers} radius/Young controls")

