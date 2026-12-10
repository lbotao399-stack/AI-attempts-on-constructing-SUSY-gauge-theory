"""R119 electric structure: finite variational and coupled-spin exact controls.
Analytic original radial DtN/Bessel subordination is proved separately."""
import sympy as s
import itertools, math
v=s.Matrix([1,s.Rational(2,3),s.Rational(-3,5)])
count=0
for n in range(1,9):
    M=s.Matrix([[n+3,1,-2],[0,n+1,1],[2,0,n+2]])
    B=M.T*M+s.eye(3)
    vals=[]
    for lam in range(13):
        x=-lam*(B+lam*s.eye(3)).inv()*v
        value=(x.T*B*x)[0]+lam*((x+v).T*(x+v))[0]
        result=lam*(v.T*v)[0]-lam*lam*(v.T*(B+lam*s.eye(3)).inv()*v)[0]
        assert value==result
        test=s.Matrix([s.Rational(lam,17),s.Rational(n,11),-s.Rational(1,9)])
        yy=(test.T*B*test)[0]+lam*((test+v).T*(test+v))[0]
        assert yy-value==((test-x).T*(B+lam*s.eye(3))*(test-x))[0]>=0
        vals.append(value);count+=2
    for k in range(1,8):
        vals=[b-a for a,b in zip(vals,vals[1:])]
        assert all((-1)**(k-1)*x>=0 for x in vals)
        count+=len(vals)

# Exact coupled Casimirs in polynomial, nonorthonormal spin basis.
def spin(n):
    j=s.Rational(n,2);Z=s.diag(*[j-k for k in range(n+1)])
    P=s.zeros(n+1);M=s.zeros(n+1)
    for k in range(1,n+1):P[k-1,k]=k
    for k in range(n):M[k+1,k]=n-k
    assert Z*P-P*Z==P and P*M-M*P==2*Z
    R=Z*Z+(P*M+M*P)/2
    assert R==j*(j+1)*s.eye(n+1)
    return Z,P,M
coupled=0
for n,m in itertools.product(range(7),range(7)):
    a,b=spin(n),spin(m)
    Z,P,M=[s.kronecker_product(x,s.eye(m+1))+s.kronecker_product(s.eye(n+1),y) for x,y in zip(a,b)]
    R=Z*Z+(P*M+M*P)/2
    x=s.Symbol('x')
    want=s.prod((x-s.Rational(j,2)*(s.Rational(j,2)+1))**(j+1) for j in range(abs(n-m),n+m+1,2))
    assert s.expand(R.charpoly(x).as_expr()-want)==0
    coupled+=1

# Symmetric powers of actual rational SU(2) matrix, verify unitary multiplication composition
# and Lie derivative right action in a polynomial representation.
I=s.I;a=s.Rational(3,5);b=s.Rational(4,5)
u=s.Matrix([[a,b],[-b,a]])
w=s.Matrix([[s.Rational(5,13)+I*s.Rational(12,13),0],[0,s.Rational(5,13)-I*s.Rational(12,13)]])
def sympow(A,n):
    x,y=s.symbols('x y')
    V=s.zeros(n+1)
    # polynomial basis of symmetric tensor, column is image of basis monomial.
    for k in range(n+1):
        expr=s.Poly(s.expand((A[0,0]*x+A[1,0]*y)**(n-k)*(A[0,1]*x+A[1,1]*y)**k),x,y)
        for l in range(n+1):V[l,k]=expr.coeff_monomial(x**(n-l)*y**l)
    return V
reps=0
for n in range(1,8):
    assert (sympow(u,n)*sympow(w,n)-sympow(u*w,n)).applyfunc(s.expand)==s.zeros(n+1)
    z=s.Symbol('z');A=s.eye(2)+z*s.Matrix([[I/2,0],[0,-I/2]])
    diff=sympow(u*A,n).diff(z).subs(z,0)
    deriv=sympow(A,n).diff(z).subs(z,0)
    assert (diff-sympow(u,n)*deriv).applyfunc(s.expand)==s.zeros(n+1)
    reps+=2
print(f"PASS {count} exact positive spectral variational/Bernstein finite-difference controls, {coupled} coupled SU(2) Casimir spectra, {reps} real-link representation and right derivative checks")

# Exact low radial-rate supersolution and high-rate rational price controls.
from fractions import Fraction as F
xx=0
for a,r0,r in itertools.product([F(i,20) for i in range(21)],range(5),range(10)):
    if r>=r0:
        assert (1-a*a)*r*(r-r0)+a*r+1>=0
        assert (1-a*a)*r*r+a*r+1>=0
        xx+=2
assert F(95,100)*(1-F(1,20))-2*F(40,2000)>F(86,100)
assert F(95,100)*(1-F(1,20))-F(40,2000)>F(88,100)
for z,T,t in itertools.product(range(1,10),range(2,12),range(2,20)):
    if z<T<=t:
        assert F(z*t,t-z)<=F(z*T,T-z)
        xx+=1
# tanh(2)>19/20 follows e^4>39, certified by finite positive series lower bound.
assert sum(F(4**n,math.factorial(n)) for n in range(7))>39
print('PASS',xx,'radial supersolution and high-rate price exact controls; low exponent .88 with symmetric heat form')
