"""Exact independent derivative/Gram/ordered-word checks.

Actual Schwartz examples are polynomials times a Gaussian. Work in
the factored polynomial module so differentiation is exact, no numeric
approximation. Tests do not prove general weighted seminorm bounds.
Coordinates are two active ones per insertion (one spatial, one normal),
other physical coordinates can be supplied independent Gaussian factors.
"""
from fractions import Fraction as Q
from itertools import product
import sympy as s
i=s.I
counts={'gaussian_linearity':0,'gaussian_commutation':0,'gaussian_path_slope':0,
        'slot_sum':0,'ordered_word':0,'tensor_Leibniz':0,'gram_linearity':0,
        'gram_norm':0,'boundary_arithmetic':0}
def eq(x,y):return s.expand(x-y)==0
def xs(k):return s.symbols('x0:'+str(2*k))
def polynomial(k,x):
    if k==0:return s.Integer(2)
    return 2+sum((j+2)*v+(j%3+1)*v**2 for j,v in enumerate(x))+s.prod(v+1 for v in x)
def D(p,x,v):
    # D_v(P exp(-x²)) = (v·grad(P) - 2(v·x)P) exp(-x²)
    return s.expand(sum(a*s.diff(p,z) for z,a in zip(x,v))-2*sum(z*a for z,a in zip(x,v))*p)
def move(p,x,v,point):
    # At point x0, f(x0-t v)/exp(-||x0||²)
    t=s.symbols('t',real=True)
    a={z:w-t*b for z,w,b in zip(x,point,v)}
    return s.expand(p.subs(a, simultaneous=True))*s.exp(2*t*sum(w*b for w,b in zip(point,v))-t**2*sum(b*b for b in v))
def sub(p,x,point):return p.subs(dict(zip(x,point)))
# Directions signed/rational, including zero, repeated insertions and rank0.
dirs=[(1,0),(0,1),(-2,3),(s.Rational(-1,2),s.Rational(2,3)),(0,0)]
for k in range(4):
    x=xs(k);p=polynomial(k,x)
    for d in dirs:
        v=d*k
        expected=sum(D(p,x,tuple(d[j%2] if j//2==r else 0 for j in range(2*k))) for r in range(k))
        assert eq(D(p,x,v),expected)
        counts['slot_sum']+=1
        for e in dirs:
            w=e*k
            assert eq(D(p,x,tuple(a+b for a,b in zip(v,w))),D(p,x,v)+D(p,x,w))
            assert eq(D(p,x,tuple(-2*a for a in v)),-2*D(p,x,v))
            counts['gaussian_linearity']+=2
            assert eq(D(D(p,x,v),x,w),D(D(p,x,w),x,v))
            counts['gaussian_commutation']+=1
        for point in [tuple(s.Rational(j,5)-1 for j in range(2*k)),
                      tuple(s.Rational(j%2-1,3) for j in range(2*k))]:
            t=s.symbols('t',real=True)
            path=move(p,x,v,point)
            # Derivative/remainder extracted exactly at t=0, not sampled t.
            dv=D(p,x,v); dv2=D(dv,x,v)
            assert s.simplify(s.diff(path,t).subs(t,0)+sub(dv,x,point))==0
            assert s.simplify(s.diff(path,t,2).subs(t,0)-sub(dv2,x,point))==0
            # f(x-tv)-f(x)+t Dpf has zero value and first derivative.
            rem=path-sub(p,x,point)+t*sub(dv,x,point)
            assert s.simplify(rem.subs(t,0))==0
            assert s.simplify(s.diff(rem,t).subs(t,0))==0
            counts['gaussian_path_slope']+=4
# Actual ordered momentum actions: spatial +i D, temporal +D.
def P(p,x,k,d):
    return s.expand(i*d[0]*D(p,x,(1,0)*k)+d[1]*D(p,x,(0,1)*k))
x=xs(2);p=polynomial(2,x)
for ds in [[],[(1,0)],[(0,1)],[(1,0),(1,0)],[(0,1),(1,0),(0,1)],
           [(s.Rational(1,2),-2),(-1,3),(1,0)],[(0,0),(1,0)]]:
    out=p
    for d in ds:
        out=P(out,x,2,d)
    # Check independent expansion over all coordinate choices. Head acts first,
    # coefficients are product of scalar signed component multipliers.
    exp=s.Integer(0)
    for choices in product(range(2),repeat=len(ds)):
        q=p;c=s.Integer(1)
        for d,coord in zip(ds,choices):
            q=D(q,x,((1,0) if coord==0 else (0,1))*2)
            c*=d[coord]*(i if coord==0 else 1)
        exp+=c*q
    assert eq(out,exp)
    counts['ordered_word']+=1
# Actual concatenated tensor product: product of (possibly rank0) Gaussian
# factors and disjoint coordinate blocks. No claim arbitrary joint tensors
# factorize as such. Repeated derivative includes every slot.
for k,l in product(range(3),repeat=2):
    x=xs(k+l);xp=x[:2*k];xq=x[2*k:]
    p=polynomial(k,xp);q=polynomial(l,xq)
    for d in dirs:
        assert eq(D(p*q,x,d*(k+l)),D(p,xp,d*k)*q+p*D(q,xq,d*l))
        counts['tensor_Leibniz']+=1
# Fixed-label actual type of row check in finite PSD model G=B*B.
# Include null radical (B maps 3 profiles to 2 plant coords).
B=s.Matrix([[1,2+i,0],[0,1,1-i]])
a=s.Matrix([1+i,2,-1]);b=s.Matrix([2-i,1,i]);z=s.Matrix([i,-2,1])
ip=lambda x,y:(s.conjugate(x.T)*y)[0]
G=lambda x,y:ip(B*x,B*y)
for c in (1,i,-i,2+3*i):
    assert eq(G(z,a+b),G(z,a)+G(z,b))
    assert eq(G(z,c*a),c*G(z,a))
    assert eq(G(c*a,z),s.conjugate(c)*G(a,z))
    assert all(eq(p,0) for p in B*(a+b)-B*a-B*b)
    assert all(eq(p,0) for p in B*(c*a)-c*B*a)
    counts['gram_linearity']+=5
for n in (1,2,5,10,32):
    an=b+(a-b)/n
    assert eq(G(an-b,an-b),G(an,an)-G(b,an)-G(an,b)+G(b,b))
    assert eq(G(an-b,an-b),G(a-b,a-b)/n**2)
    counts['gram_norm']+=2
# Nontrivial signed/asymmetric trials for wrong shortcuts.
k=2;x=xs(k);p=polynomial(k,x);d=(1,2);v=d*k
mutants={
 'translation_plus_direction_sign':(D(p,x,v),-D(p,x,v)),
 'only_first_slot_derivative':(D(p,x,v),D(p,x,(1,2,0,0))),
 'wrong_spatial_minus_i':(P(p,x,k,(1,0)),-i*D(p,x,(1,0)*k)),
 'wrong_energy_negative_sign':(P(p,x,k,(0,1)),-D(p,x,(0,1)*k)),
 'drop_repeated_derivative':(P(P(p,x,k,(1,0)),x,k,(1,0)),P(p,x,k,(1,0))),
 'ignore_mixed_direction':(P(p,x,k,(1,2)),P(p,x,k,(1,0))),
 'drop_tensor_second_term':(D(x[0]*x[2],x,v),D(x[0],x[:2],d)*x[2]),
 'wrong_scalar_conjugation':(G(z,i*a),-i*G(z,a)),
 'wrong_first_slot_scalar':(G(i*a,z),i*G(a,z)),
 'omit_cross_gram':(G(b,b)+G(b,b),G(b-b,b-b)),
}
for name,(lhs,rhs) in mutants.items():assert not eq(lhs,rhs),name
# Boundary guards: weak-row convergence can fail to be strong (e_n).
# Finite coordinates q supported in first m slots eventually see zero row,
# but Gram diagonal stays one. Strong CLM proof uses all four entries.
for m in (1,2,8,32,128):
    q=[Q(j+1,m) for j in range(m)]+[Q(0)]
    en=[Q(0)]*m+[Q(1)]
    assert sum(a*b for a,b in zip(q,en))==0
    assert sum(a*a for a in en)==1
    counts['boundary_arithmetic']+=2
# Domain distinction analytic: on periodic L2 circle P=-i d/dx, the
# dense smooth derivative-stable C_c^infty(0,1) does not graph-approximate
# constant 1: trace at endpoint is continuous in H^1. This is not a
# counterexample to actual span but prohibits inferring graph-core from
# mere dense all-ordered momentum invariance, without extra proof.
print('PASS independent exact Gaussian/Gram/ordered differentiation checks:',counts)
print('PASS',len(mutants),'mutants:',', '.join(mutants))
print('Analytic scope guards: weak rows not strong norm; dense derivative-stable smooth subspace need not be graph-core. All tests factored Gaussian or finite algebra, not physical source proof.')
