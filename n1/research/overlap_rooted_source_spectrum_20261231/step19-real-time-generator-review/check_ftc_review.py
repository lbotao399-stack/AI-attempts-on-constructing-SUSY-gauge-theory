"""Independent exact oriented-time primitives and generator-domain identities.

Formal u=exp(i theta), t=k theta for signed integer k. The exponential
primitive is evaluated exactly, with h=0 treated separately. Compare
weighted and unweighted operator equations in a rational orthogonal
rotated basis, never a floating diagonalization.
"""
import sympy as s
from itertools import product
from fractions import Fraction as Q
u=s.symbols('u', nonzero=True)
theta=s.symbols('theta',real=True)
I=s.eye(3); i=s.I
Qm=s.Matrix([[s.Rational(3,5),-s.Rational(4,5),0],[s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])*s.Matrix([[1,0,0],[0,s.Rational(5,13),-s.Rational(12,13)],[0,s.Rational(12,13),s.Rational(5,13)]])
def equal(A,B):return all(s.expand(x)==0 for x in A-B)
assert equal(Qm.T*Qm,I)
def M(vals):return Qm*s.diag(*vals)*Qm.T
def R(h):return M([s.Rational(1,1+n) for n in h])
def H(h):return M(h)
def U(h,k):return M([u**(k*n) for n in h])
def X(h,k):return M([u**(k*n)*s.Rational(1,1+n) for n in h])
def J(h,k):
    # Integrate from 0 to **signed** k theta, incl constant mode h=0.
    return M([k*theta if n==0 else (u**(k*n)-1)/(i*n) for n in h])
def K(h,k):
    return M([(k*theta if n==0 else (u**(k*n)-1)/(i*n))*s.Rational(1,1+n) for n in h])
x=s.Matrix([1,2+i,-1+i])
counts={'scalar_derivatives':0,'weighted_FTC':0,'range_FTC':0,'converse_domain':0,'graph_covariance':0,'fixed_vector':0}
t=s.symbols('t',real=True)
for h in (0,1,2,3,7):
    r=s.Rational(1,1+h);p=r*s.exp(i*h*t)
    assert s.simplify(s.diff(r*p,t)-i*(1-r)*p)==0
    assert s.simplify(s.diff(s.exp(i*h*t),t).subs(t,0)-i*h)==0
    integrand=s.exp(i*h*t)
    primitive=t if h==0 else (integrand-1)/(i*h)
    assert s.simplify(s.diff(primitive,t)-integrand)==0
    counts['scalar_derivatives']+=3
for h in product((0,1,3),repeat=3):
    r=R(h);g=H(h);v=i*g*x
    assert equal(r*v,i*(x-r*x))
    assert equal(r*(x-i*v),x)
    assert equal((g+I)*r,I)
    assert equal(g*x,-i*v)
    counts['converse_domain']+=4
    for k in (-3,-1,0,1,2):
        q=U(h,k); p=X(h,k); j=J(h,k); w=K(h,k)
        assert equal(r*(p-r),i*(I-r)*w)
        counts['weighted_FTC']+=1
        assert equal(q*r-r,i*j*(I-r))
        counts['range_FTC']+=1
        assert equal(g*q*x,q*g*x)
        assert equal(q*r,r*q)
        counts['graph_covariance']+=2
        for idx,hj in enumerate(h):
            if hj==0:
                vacuum=Qm[:,idx]
                assert equal(q*vacuum,vacuum)
                assert equal(i*g*vacuum,s.zeros(3,1))
                counts['fixed_vector']+=2
# Meaningful asymmetric/range and time sign negative controls.
h=(0,1,3);r=R(h);g=H(h);v=i*g*x
q=U(h,-2);p=X(h,-2);j=J(h,-2);w=K(h,-2)
mutants={
    'drop_R_left_weighted_FTC':(p-r,i*(I-r)*w),
    'drop_i_weighted_FTC':(r*(p-r),(I-r)*w),
    'negative_oriented_integral_sign':(r*(p-r),-i*(I-r)*w),
    'absolute_value_time':(r*(p-r),i*(I-r)*K(h,2)),
    'incorrect_resolvent_shift':(r*(p-r),i*(I+r)*w),
    'domain_inverse_wrong_sign':(r*(x+i*v),x),
    'generator_derivative_wrong_sign':(v,-i*g*x),
    'missing_R_on_range_left':(q-r,i*j*(I-r)),
}
for name,(A,B) in mutants.items():assert not equal(A,B),name
# Infinite-dimensional scope guard: H=diag(n), n>=1.
# x_n=1/n in ell2, but coordinatewise putative derivative i has
# unbounded l2 partial norm. y_n=1/n in ell2, R y lies in dom H,
# but not ran R^2 because preimage under R^2 has (n+1)/n entries.
norm_guards=0
for N in (1,2,3,8,16,32,128,512):
    for n in range(1,N+1):
        rn=Q(1,n+1);xn=Q(1,n);yn=Q(1,n)
        assert n*xn==1
        assert n*rn*yn==Q(1,n+1)
        assert rn*yn/(rn*rn)==Q(n+1,n)>=1
        norm_guards+=3
    assert sum(n*n*Q(1,n)**2 for n in range(1,N+1))==N
    assert sum(Q(n+1,n)**2 for n in range(1,N+1))>=N
    norm_guards+=2
counts['domain_boundary_arithmetic']=norm_guards
print('PASS exact symbolic identities:',counts)
print('PASS',len(mutants),'wrong formula mutants:',', '.join(mutants))
print('Analytic guards: x_n=1/n not in dom H (derivative partial norm²=N); R y with y_n=1/n is in dom H but not ran R² (preimage partial norm²>=N).')
