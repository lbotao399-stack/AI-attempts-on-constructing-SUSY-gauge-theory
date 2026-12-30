"""Exact comparison and magnetic normal ordering for variable side length."""
import sympy as s

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

Q, I = s.Rational, s.I
x, a, rho, t, y, n, mu, b, moment, r = s.symbols('x a rho t y n mu b moment r', real=True)

def zero(p):
    assert s.cancel(s.expand(p)) == 0, p

def positive_coefficients(p):
    """For nonnegative t,r, check a polynomial has nonnegative coefficients."""
    assert all(c >= 0 for c in s.Poly(p,t,r).coeffs())

def on_interval(p):
    """t=(2/125)*r/(1+r) covers [0,2/125) and closure covers the endpoint."""
    num,den = s.cancel(p.subs(t,Q(2,125)*r/(1+r))).as_numer_denom()
    positive_coefficients(num)
    positive_coefficients(den)
    assert den.subs(r,0) > 0

# Symbolic translation and comparison for a centered Gaussian.
exponent = -a*t*n**2/2
for step in [-1,1]:
    zero(exponent.subs(n,n+step)-exponent + a*t/2 + step*a*t*n)
# For the representative -M/2 the wrapped lower neighbor has the
# opposite sign of the unwrapped upper neighbor, hence the same square.
M = s.Symbol('M', positive=True)
zero((M/2-1)**2-(-M/2+1)**2)
assert s.expand((-M/2-1)**2-(M/2-1)**2) == 2*M

# Six integrations from 0. Last derivative is >=0 by cosh>=1>=cos.
f = s.cos(x)+rho*s.cosh(a*x)-(1+rho+(rho*a**2-1)*x**2/2+x**4/12)
for j in range(6):
    zero(s.diff(f,x,j).subs(x,0) - (rho*a**4-1 if j == 4 else 0))
zero(s.diff(f,x,6) - (rho*a**6*s.cosh(a*x)-s.cos(x)))
# exp(-y) - 1 + y - .49 y² has nonnegative second derivative for
# 0 <= y <= .01 by exp(-y) >= 1-y.
e = s.exp(-y)-1+y-Q(49,100)*y**2
zero(e.subs(y,0))
zero(s.diff(e,y).subs(y,0))
zero(s.diff(e,y,2) - s.exp(-y) + Q(98,100))
width = 1+t/6
arg = width*t/2
lower = 1-arg+Q(49,100)*arg**2
on_interval(Q(1,100)-arg)
on_interval(lower - (1-t/2+t**2/26))
on_interval(lower*width**2 - (1-Q(17,100)*t))
for k in [4,6]:
    on_interval(lower*width**k-1)
loss = Q(17,200)
zero(x**4/12-loss*t*x**2+3*loss**2*t**2 - (x**2-6*loss*t)**2/12)
assert Q(1,26)-3*loss**2 > Q(1,64)
print("Gaussian symbol checked through six derivatives and positive interval polynomials")

# Magnetic normal ordering. A term (i,j) represents U^i V^j,
# with UV=qVU, q=(1-i*b/2)/(1+i*b/2), b=2tan(t/2).
q = (1-I*b/2)/(1+I*b/2)
def add(*terms):
    out = {}
    for scalar,expr in terms:
        for k,c in expr.items():
            out[k] = out.get(k,0) + scalar*c
    return out

def mul(X,Y):
    return add(*[(v*w*q**(-j*k),{(i+k,j+l):1})
                 for (i,j),v in X.items() for (k,l),w in Y.items()])

def adj(X):
    return {(-i,-j):s.conjugate(v)*q**(-i*j) for (i,j),v in X.items()}

one = {(0,0):1}
U,V = {(1,0):1},{(0,1):1}
def kinetic(T):
    return add((1,one),(-Q(1,2),T),(-Q(1,2),adj(T)))
def sine(T):
    return add((-I/2,T),(I/2,adj(T)))

A,B = kinetic(U), kinetic(V)
L = add((1,A),(1,B))
P = add((1,mul(A,A)),(1,mul(B,B)))
cross = add((1,one),(-1,L),(Q(1,2),mul(L,L)),(-Q(1,2),P))
for sign in [1,-1]:
    h = add((1,sine(U)),(sign*I,sine(V)))
    lhs = mul(adj(h),h)
    diff = add((1,lhs),(-2,L),(1,P),(sign*b,cross))
    for z in diff.values():
        zero(z)
    if sign == -1:
        assert s.cancel(add((1,lhs),(-2,L),(1,P),(b,cross))[(1,1)]) != 0
for z in add((1,mul(add((1,A),(-1,B)),add((1,A),(-1,B)))),
             (-2,P),(1,mul(L,L))).values():
    zero(z)
print("Exact Weyl skew norm, opposite-sign control and Jensen square checked")

# All terms in the following decomposition are nonnegative in the range
# 0 <= t <= b <= 2, mu <= t/2-t²/64, moment >= mu²/2.
skew = 2*mu-b*(1-mu+mu**2/2)-(1-b/2)*moment
slack = ((1-b/2)*(moment-mu**2/2) + (b-t)*(1-mu/2)**2
         + t*mu**2/4 + (t/2-mu)*(3*t/4-mu/2)
         + 2*(t/2-t**2/64-mu))
zero(Q(11,32)*t**2-skew-slack)
on_interval(1-t-Q(98,100))
assert 4*Q(11,32) == Q(11,8) < Q(3,2)
print("Uniform bound 11 theta^2 / 8 within ScaleTrial; c >= 0.984")
