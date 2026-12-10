"""Independent R119 exact algebra controls. Not a radial PDE/physical site proof."""
from sympy import *
from fractions import Fraction as F

# Hardy identity and log-radial gauge transform on unit interval, vanishing at both boundaries.
x=symbols('x', positive=True)
for n in range(1,7):
    z=x**n*(1-x)*(1+2*x**2)
    w=x*z
    lhs=integrate(x**3*diff(w,x)**2,(x,0,1))
    rhs=integrate(x**3*z**2+x**5*diff(z,x)**2,(x,0,1))
    # The gradient term has w'=z+x z'. Integration by parts
    # of 2x^4 z z' gives −4x^3 z², hence lhs=∫x⁵ z'²−3x³ z².
    assert lhs==rhs-4*integrate(x**3*z**2,(x,0,1))
    assert lhs-integrate(x*w*w,(x,0,1))==integrate(x*(diff(x*w,x))**2,(x,0,1))>=0
print('6 exact Hardy completion/scale controls')

# Truncated finite positive spectral mixing: exact λ divided differences
# and exponential moment bounds. Fixed atomic μ arbitrary positive weights.
t_list=[F(1),F(5,3),F(13,2),F(37)]
weights=[F(7,11),F(1,9),F(5,13),F(17,23)]
N=0
def f(t,lam): return lam*t/(t+lam)
for c in [F(1,17),F(3,8),F(15,16)]:
    for t in t_list:
        assert c*t/(t-c) <= 2*c/(1-c)*f(t,F(1))
        N+=1
for k in range(1,6):
    for start in range(3):
        ys=[sum(w*f(t,F(start+i,3)) for t,w in zip(t_list,weights)) for i in range(k+1)]
        dz=sum(F((-1)**(k-i))*F(binomial(k,i))*ys[i] for i in range(k+1))
        assert (-1)**(k-1)*dz>0
        N+=1
print(N,'positive spectral-mixing/exponential-tail controls')

# Quaternion real-vector right derivative and normalized Casimir.
a,b,c,d=symbols('a b c d', real=True)
q=(a,b,c,d); norm=a*a+b*b+c*c+d*d
axes=((-b,a,d,-c),(-c,-d,a,b),(-d,c,-b,a))
def D(f,i):
    if isinstance(f,MatrixBase):return f.applyfunc(lambda v:D(v,i))
    return expand(sum(v*diff(f,z)/2 for z,v in zip(q,axes[i])))
def R(f):
    return -sum((D(D(f,i),i) for i in range(3)),zeros(*f.shape) if isinstance(f,MatrixBase) else 0)
def X(f):
    return f.applyfunc(expand) if isinstance(f,MatrixBase) else expand(f)
def on_sphere(f):
    if isinstance(f,MatrixBase):return f.applyfunc(on_sphere)
    return expand(rem(expand(f),norm-1,a))
U=Matrix([[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],
          [2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],
          [2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d]])
S=[D(U,i).subs({a:1,b:0,c:0,d:0}) for i in range(3)]
assert X(U.T*U-norm**2*eye(3))==zeros(3)
for i in range(3):
    assert X(D(U,i)-U*S[i])==zeros(3)
    assert S[i].T==-S[i]
def Drho(f,i):return X(D(f,i)+S[i]*f)
def Rrho(f):return X(-sum((Drho(Drho(f,i),i) for i in range(3)),zeros(3,1)))
assert X(-sum((A*A for A in S),zeros(3)))==2*eye(3)
counts=0
for n in range(1,5):
    f=Matrix([expand(re((a+I*b)**n)),expand(im((a+I*b)**n)),expand(re((c+I*d)**n))])
    base=Rational(n*(n+2),4)
    assert X(R(f)-base*f)==zeros(3,1)
    g=X(U*f)
    assert X(R(g)-U*Rrho(f))==zeros(3,1)
    assert X(Rrho(R(f))-R(Rrho(f)))==zeros(3,1)
    # Spectral projectors on coupled output via known possible spins.  n=1,
    # possible modes are degree 1 and 3 only. For n>=2, also degree n-2.
    deg=range(abs(n-2),n+3,2)
    vals=[Rational(m*(m+2),4) for m in deg]
    parts=[];rho_parts=[]
    for val in vals:
        p=g;prho=f
        for w in vals:
            if w==val:continue
            p=X((R(p)-w*p)/(val-w))
            prho=X((Rrho(prho)-w*prho)/(val-w))
        assert X(R(p)-val*p)==zeros(3,1)
        assert X(U*prho-p)==zeros(3,1)
        parts.append(p);rho_parts.append(prho)
        counts+=2
    assert X(sum(parts,zeros(3,1))-g)==zeros(3,1)
    assert X(sum(rho_parts,zeros(3,1))-f)==zeros(3,1)
    # Use arbitrary strictly positive rational spin multiplier values and verify
    # inverse direction pointwise on the sphere: no limit/domain assertion.
    kbase=Rational(1,n+3)
    kvals=[Rational(1,m+3) for m in deg]
    left=X(sum((kbase*p/k for k,p in zip(kvals,parts)),zeros(3,1)))
    right=X(U*sum((kbase*p/k for k,p in zip(kvals,rho_parts)),zeros(3,1)))
    assert left==right
    counts+=1
print(counts,'exact actual quaternion-polynomial coupled-Casimir and inverse-ratio controls')

# Independent log-radial cutoff constants and supersolution residual identities.
r,r0,h,h0,hprime=symbols('r r0 h h0 hprime', positive=True)
Dx=lambda f:r*diff(f,r)
w=exp(-h*r)
v=exp(-h0*(r-r0))
res=expand((-r*hprime*w-Dx(Dx(w))+(1+r*r)*w)/w)
assert expand(res.subs(hprime,r0*(1-h*h))-((1-h*h)*r*(r-r0)+h*r+1))==0
res_v=expand((-Dx(Dx(v))+(1+r*r)*v)/v)
assert expand(res_v-((1-h0*h0)*r*r+h0*r+1))==0
# tanh 2 > 19/20 iff exp(4)>39: positive exponential series lower bound
from math import factorial
assert sum(F(4**k,factorial(k)) for k in range(6))>39
a0=F(19,20); frac0=F(1,20); tb=40; cap=F(1,2000)
p=a0*(1-frac0)
assert p==F(9025,10000)
assert p-2*tb*cap==F(8625,10000)>F(86,100)
assert p-tb*cap==F(8825,10000)>F(88,100)
assert 4*F(86,100)==F(344,100)>3
assert 4*F(88,100)==F(352,100)>3
# Envelopes and moment denominators on a grid of exact rational parameters.
checks=0
for i in range(20):
    r=F(1,20)+F(i,20)
    actual=2*(1-r)+a0*(r-frac0)
    assert actual>=p
    for aa in [F(0),F(1,20),F(19,20),F(1)]:
        assert (1-aa*aa)*r*(r-frac0)+aa*r+1>=0
        assert (1-aa*aa)*r*r+aa*r+1>=0
        checks+=2
for rr in [F(1),F(13,8),F(11,3),F(27)]:
    for zz in [F(1,1000),F(1,3),F(1,2),F(199,200)]:
        # normalize high-rate threshold T=1; scale z,t by T for arbitrary positive T.
        assert zz*rr/(rr-zz)<=zz/(1-zz)
        checks+=1
print(checks,'exact supersolution sign and high-moment inequalities; analytic residual identities and .8625/.8825 rate constants')

# Two-link central factor and one full-to-half midpoint substitution.
# Matrix diagnostic only; the actual joint thermal bound is analytic R118.
d1=diag(Rational(99,100),Rational(197,200),1)
d2=diag(Rational(49,50),1)
d=kronecker_product(d1,d2)
k=diag(*[Rational(1,i+2) for i in range(6)])
old=k*k
hi=old*d.inv()
a=zeros(6); a[0,2]=1; a[3,5]=-2; a[2,3]=Rational(7,8); a[5,4]=3
b=zeros(6); b[1,4]=2; b[5,0]=Rational(1,9); b[2,2]=-1; b[0,5]=3
delta=a-d*a*d.inv()
P=k.inv()*a*k*k*b*k.inv()
Phi=k*hi.inv()*a*hi*b*k.inv()
err=k.inv()*delta*k*k*b*k.inv()
assert P-Phi==err
assert P.T-Phi.T==err.T
assert all(not a[i,j] and not delta[i,j] or a[i,j] for i in range(6) for j in range(6))
assert P-Phi != k.inv()*(a-d.inv()*a*d)*k*k*b*k.inv()
print('36 exact support checks; two-link midpoint and adjoint substitution, detecting incorrect inverse order')
