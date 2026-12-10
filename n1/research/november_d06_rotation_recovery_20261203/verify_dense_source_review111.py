"""Independent product SU(2) Haar test (class coordinates), not a Wilson lattice."""
import sympy as s
x,y=s.symbols('x y', real=True)
def moment(n):
    return s.S.Zero if n%2 else s.catalan(n//2)/4**(n//2)
def haar(f):
    poly=s.Poly(s.cancel(f),x,y)
    return sum(t*moment(i)*moment(j) for (i,j),t in poly.terms())
# SU(2) with T_i=-i sigma_i/2: these radial coefficients include its normalization.
g=lambda u:(1-u**2)/4
for c in (s.Rational(1,2),s.Rational(-2,3)):
    z=1+c*x*y; w=z**6; F=6*s.log(z)
    A,B,C=[s.diff(F,*v) for v in [(x,), (y,), (x,y)]]
    def score(u,H):
        return s.factor(-g(u)*(s.diff(H,u)+H**2)+3*u*H/4)
    S,T=score(x,A),score(y,B); Z=haar(w)
    E=lambda v:haar(w*v)/Z
    assert E(S)==E(T)==0
    square=C**2*g(x)*g(y); mixed=-A*B*C*g(x)*g(y)
    assert E(S*T)==E(square+mixed)
    assert E(square)>0 and E(mixed)!=0
    b=x**2+y+x*y; h=y**2+x+x*y
    cov=lambda b,h:E(b*h)-E(b)*E(h)
    side=4*cov(b,h)+2*E(A*g(x)*s.diff(h,x)+B*g(y)*s.diff(b,y))+E(square+mixed)
    assert cov(-2*b-S,-2*h-T)==side
    print('positive product-SU(2) Haar law c=%s: full covariance %s; K square %s; pqK %s' %
          (c,side,E(square),E(mixed)))
