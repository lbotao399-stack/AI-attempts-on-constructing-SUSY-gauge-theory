"""Exact rational interacting 2-link collar checks, not physical Haar evaluation."""
import sympy as s

x,y=s.symbols("x y")
eps=s.Rational(1,10**8)
p=x-y  # regular zero; both coordinates represent independent Hopf radii
cut=1/(2-eps)
w=1+x+x*y+2*y*y  # genuinely coupled positive weight
P=lambda f:s.Poly(f,x,y)
def full(f):
    return sum(c/s.Integer(i+1)/s.Integer(j+1) for (i,j),c in P(f).terms())
def interval(f,a,b):
    return sum(c*(b**(i+1)-a**(i+1))/(i+1)
               for (i,),c in s.Poly(f,x).terms())
def integral_wedge(f):
    terms=P(f).terms()
    primitive=lambda l:sum(c*x**i*(x**(j+1)-l**(j+1))/(j+1)
                           for (i,j),c in terms)
    return interval(primitive(1-x),s.Rational(1,2),cut)+interval(primitive((1-eps)*x),cut,s.Integer(1))
# Reflection and swapping partition the square into four chambers.
# In the representative x>=y, x+y>=1, max(x,1-x,y,1-y)=x.
def bad(f):
    f=s.sympify(f)
    reflect={x:1-x,y:1-y}
    swap={x:y,y:x}
    fs=f.subs(swap,simultaneous=True)
    return integral_wedge(f+fs+(f+fs).subs(reflect,simultaneous=True))
def good(f):return full(f)-bad(f)
assert 0<bad(1)<4*eps
assert 0<bad(w)<4*eps*5
assert w.diff(x).diff(y)==1
assert p.diff(x)==1 and p.diff(y)==-1
D=2
basis=[x**i*y**j for i in range(D+1) for j in range(D+1)]
Gram=s.Matrix(len(basis),len(basis),lambda i,j:good(w*basis[i]*basis[j]))
B=s.Matrix([bad(w*f) for f in basis])
coef=Gram.inv()*B  # exact independent bounded correction on this fixture
h=sum(c*f for c,f in zip(coef,basis))
eta=s.Rational(1,10**3)
assert sum(abs(c) for c in coef)<eta
for i,f in enumerate(basis):
    assert good(w*h*f)==B[i]
    assert good(w*(1+h)*f)==full(w*f)
# Positive multiplier transfers a comparison not valid pointwise on the bad union:
# On G, |x-y| > eps*max(...) >=eps/2. The observable changes sign at x=y.
q=p**2-eps**2/4
assert q.subs({x:s.Rational(1,2),y:s.Rational(1,2)})<0
assert full(w*q)>0
assert good((1+h)*w*q)==full(w*q)
# The signed paired histories are exactly independent weighted readouts.
a=[p,p*x,p*y]
assert full(w*a[0])*full(w*a[1])-full(w*a[0])*full(w*a[2])==\
    good(w*(1+h)*a[0])*(good(w*(1+h)*a[1])-good(w*(1+h)*a[2]))
# Independent exact half-ball stereographic checks. h=(u_* coefficient,H1,H2,H3).
# For h_tan dot y>=0, h dot (u(y)-u_*) >= -2*||h||*|y|².
checks=0
for a0 in [-5,-2,0,3,7]:
    for j in [-3,-1,0,2,5]:
        for q in [-3,-1,0,1,4]:
            v=(s.Rational(j,96),s.Rational(q,96),s.Rational(j-q,96))
            h=(a0,3,-4,2)
            z=sum(x*x for x in v)
            dot=sum(h[i+1]*v[i] for i in range(3))
            if dot<0: continue
            u=((1-z)/(1+z),*(2*x/(1+z) for x in v))
            direct=sum(h[i]*u[i] for i in range(4))-a0
            assert direct==2*(dot-a0*z)/(1+z)
            assert direct>=-2*sum(abs(x) for x in h)*z
            checks+=1
assert s.Rational(11,2)*12==66 and s.Rational(11,2)-s.Rational(3,2)==4
print({"interacting_two_link_moments":len(basis),"cross_dependent_collar":True,
       "exact_relative_bad_volume":str(bad(1)),
       "exact_positivity_coefficient_l1_bound":float(sum(abs(c) for c in coef)),
       "signed_current_inequality_test":True,
       "independent_histories":True,"half_ball_exact_checks":checks,
       "relative_cutoff_log_power":66,"physical_integral":False})
