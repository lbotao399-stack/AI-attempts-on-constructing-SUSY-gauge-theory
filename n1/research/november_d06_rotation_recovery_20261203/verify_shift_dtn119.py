"""Exact finite supports for R119 symmetric real variation, weighted trace,
paired-spin estimate and joint angular/cauchy budgets (not a native measure)."""
import sympy as s
import itertools, math
from fractions import Fraction as F
I=s.I;Id=s.eye(2)
G=[-I*s.Matrix([[0,1],[1,0]]),-I*s.Matrix([[0,-I],[I,0]]),-I*s.diag(1,-1)]
def R(t,axis):return (1-t*t)/(1+t*t)*Id+(2*t/(1+t*t))*G[axis]
U=[R(s.Rational(1,2),k) for k in range(3)]+[R(s.Rational(2,3),0)]
def pl(us):return s.expand(s.trace(us[0]*us[1]*us[2].inv()*us[3].inv())/2)
cnt=0
for pp in itertools.product((s.Rational(0),s.Rational(3,100),s.Rational(-7,100)),repeat=4):
    for seed in range(4):
        us=U[seed:]+U[:seed]
        plus=[R(t,(i+seed)%3)*u for i,(t,u) in enumerate(zip(pp,us))]
        minus=[R(-t,(i+seed)%3)*u for i,(t,u) in enumerate(zip(pp,us))]
        a,b,c=pl(us),pl(plus),pl(minus)
        th=sum(2*abs(t) for t in pp) # theta=2 arctan(t) <=2|t|
        assert abs(2*a-b-c)<=th**2
        assert a-b<=c-a+th**2 # exact v inverse log inequality
        cnt+=2

# 4-state exact positive trace, projection deliberately not commuting with W or R.
P=s.Matrix([[s.Rational(1,2),s.Rational(1,2),0,0],[s.Rational(1,2),s.Rational(1,2),0,0],[0,0,0,0],[0,0,0,0]])
k=2*s.eye(4);J=s.diag(s.Matrix([[2,1],[1,2]]),s.Matrix([[3,1],[0,2]]))
C=J*J.T;K=k*k;X=k*C*k
W=s.diag(2,7,3,5)
R0=s.eye(4)+s.Rational(1,5)*s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
assert P*X==X*P and P*W!=W*P and P*R0!=R0*P and J*W!=W*J
# W in physical problem scalar commutes with J (link gauge vs Fock).
# In this reduced gauge-only fixture use J diagonal with P commuting X.
J=s.diag(2,2,3,4);C=J*J.T;X=k*C*k
assert J*W==W*J and P*X==X*P
tc=0
for n in range(4,11):
    left=s.trace(P*X**(n-1)*R0*k*J*W*J.T*k*R0)
    right=s.trace(P*(C*K)**(n-2)*C*K*R0*C*W*K*R0)
    assert left==right
    for l in range(n-1):
        assert s.trace(X**l*P*X**(n-1-l)*R0*k*J*W*J.T*k*R0)==left
        tc+=1
    assert s.trace(P*X**(n-1)*R0*P*k*C*W*k*R0)!=left
    tc+=2

# exact unit complex rotation: second centered differences cost chord² n².
pc=0
for t in range(1,11):
    rc=F(t,13)
    z=s.Rational((1-rc*rc).numerator,(1-rc*rc).denominator)/s.Rational((1+rc*rc).numerator,(1+rc*rc).denominator)
    q=s.Rational((2*rc/(1+rc*rc)).numerator,(2*rc/(1+rc*rc)).denominator)
    zz=z+I*q
    assert s.expand(zz*s.conjugate(zz))==1
    powz=s.Integer(1)
    for n in range(1,41):
        powz=s.expand(powz*zz)
        # eigenangle convention 2j integer powers. j=n/2.
        assert 0<=1-s.re(powz)<=n*n*(1-z)
        pc+=1

# Real polynomial constant and derivative cost bookkeeping.
rc=0
for n in range(1,101):
    u=F(43*n,10000)
    assert F(101,100)*u-(F(101,100)*u)**3/24>=u
    assert 2*F(101,100)**2*(1+F(1,50))*u*u<=F(91,100)*u
    rc+=2
for h1,h2,h3 in itertools.product(range(1,7),repeat=3):
    h=h1+h2+h3;r=F(7,100)
    val=math.prod(F(math.factorial(m),1)/(r*F(m,h))**m for m in (h1,h2,h3))
    assert val<=(F(h,1)/r)**h
    rc+=1
assert 2*F(95,100)*F(43,100)*4>3
print(f"PASS {cnt} rational simultaneous symmetric real plaquette controls, {tc} noninvariant W two-cut trace checks, {pc} exact paired unitary spin controls, {rc} chord/radius/far budgets.")

