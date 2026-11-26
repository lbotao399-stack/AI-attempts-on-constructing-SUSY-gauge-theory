"""Independent symbolic check of Wilson vertices, angular fourth derivatives and radial integral."""
import sympy as S

s,t,x,u = S.symbols('s t x u', real=True)
a,b,da,db = S.symbols('a b da db', nonzero=True)
# Transverse source in direction 1, momentum injection in direction 0.
unit = S.eye(4)
spin = 2*S.I*t*(unit[:,1]*unit[:,0].T-unit[:,0]*unit[:,1].T)
orb = -2*S.I*u*x*unit
# The closed color trace of two real adjoint generators is -C_A.
assert S.expand(((orb-spin)*(orb+spin)).trace()) == -16*u**2*x**2-8*t**2
# Exchange of the two squared momenta at the ordered tadpole.
div = (b-a)/t
orbital = ((div-da)/t)/a+((db-div)/t)/b-div**2/(a*b)
assert S.cancel(orbital - (db/b-da/a)/t) == 0
# Chain rule with y=s+2*u0*t+t^2 and normalized four-sphere moments.
phi=S.Function('phi'); h=S.diff(phi(s+2*u*t+t*t),t,4).subs(t,0).doit()
expected=12*phi(s).diff(s,2)+48*u*u*phi(s).diff(s,3)+16*u**4*phi(s).diff(s,4)
assert S.simplify(h-expected)==0
moments =[S.factorial2(2*k-1)*s**(k+1)/S.prod(4+2*j for j in range(k+1)) for k in range(3)]
assert moments==[s/4,s**2/24,s**3/64]
coeffs=[S.cancel(2*z*value/(j+1)) for z,value,j in zip([12,48,16],moments,[2,3,4])]
assert coeffs==[2*s,s**2,s**3/10]
assert sum(v/s**(j-1)*(-1)**(j+1)*S.factorial(j) for v,j in zip(coeffs,[2,3,4])) == -S.Rational(2,5)
# Hermite reduction of s^2*(d/ds[1/f(s)])^2, f(s)=s+(1+s)^(-9).
q=S.QQ
P=S.Poly(1+s*(1+s)**9,s,domain=q); D=P.diff(); inv=S.invert(D,P)
N=S.Poly(s**2*(1+s)**16*(9-(1+s)**10)**2,s,domain=q)
w=(1+s)**9/P.as_expr(); assert S.cancel(s**2*S.diff(w,s)**2-N.as_expr()/P.as_expr()**4)==0
rational=0
primitive=0
original=N
for j in [4,3,2]:
    A=(-N*inv).mul_ground(S.Rational(1,j-1)).rem(P)
    N=(N+(j-1)*A*D-A.diff()*P).exquo(P)
    rational -= A.eval(0)
    primitive += A.as_expr()/P.as_expr()**(j-1)
assert rational==S.Rational(46379757019983328450,277205054565890997363)
assert N.degree()<=8
assert S.cancel(original.as_expr()/P.as_expr()**4-primitive.diff(s)-N.as_expr()/P.as_expr())==0
print('Orbital radial integral after the angular trace: 16/5')
print('Spin integral rational boundary:', rational)
print('Residual simple-pole numerator coefficients, descending degree:', N.all_coeffs())
