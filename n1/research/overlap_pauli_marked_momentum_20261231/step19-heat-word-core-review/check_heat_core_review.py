"""Independent exact finite checks + distinct analytic scope guards.
u=exp(-1/6) formal, exact powers/graph identities on rotated spectrum;
scalar factorial check uses finite Taylor lower bound, not float.
Support tests operate with rational boxes incl degeneracies/empty
support/empty configuration; no finite test claims Schwartz compactness.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial
import sympy as sp
u=sp.symbols('u',positive=True)
I=sp.eye(3)
M=sp.Matrix([[sp.Rational(3,5),-sp.Rational(4,5),0],[sp.Rational(4,5),sp.Rational(3,5),0],[0,0,1]])*sp.Matrix([[1,0,0],[0,sp.Rational(5,13),-sp.Rational(12,13)],[0,sp.Rational(12,13),sp.Rational(5,13)]])
def matrix(v):return M*sp.diag(*v)*M.T
def eq(A,B):return all(sp.expand(x)==0 for x in A-B)
assert eq(M.T*M,I)
def H(h):return matrix(h)
def R(h):return matrix([sp.Rational(1,1+x) for x in h])
def T(h,s,k):
    p=[6*Q(s)*x for x in h]
    assert all(x.denominator==1 and x>=0 for x in p)
    return matrix([x**k*u**int(e) for x,e in zip(h,p)])
counts={'matrix_recurrence':0,'matrix_graph_power':0,'matrix_commute':0,
        'taylor_bound':0,'support_boxes':0,'cross_gram':0,'analytic_guard_arithmetic':0}
for h in product((0,1,4),repeat=3):
    g=H(h);r=R(h)
    for s in (Q(1,6),Q(1,2),Q(5,6),Q(2)):
        e=T(h,s,0)
        for k in range(6):
            t=T(h,s,k);t1=T(h,s,k+1)
            assert eq(r*(t1+t),t)
            counts['matrix_recurrence']+=1
            assert eq(g**k*e,t)
            assert eq(g*t,t1)
            counts['matrix_graph_power']+=2
            assert eq(g**k*e,e*g**k)
            assert eq(T(h,Q(1,3),0)*t,T(h,s+Q(1,3),k))
            counts['matrix_commute']+=2
# Exact Taylor monomial dominance incl E=0 and k=0. Lower Taylor sum
# is <= actual exp(x); using reciprocal gives upper norm check.
for E,s,k in product((Q(0),Q(1,11),Q(1,2),Q(1),Q(4),Q(17),Q(100)),
                     (Q(1,17),Q(1,2),Q(1),Q(5)),range(13)):
    x=s*E
    lower=sum((x**j)/factorial(j) for j in range(k+5))
    assert x**k <= factorial(k)*lower
    assert E**k/lower<=Q(factorial(k))/s**k
    counts['taylor_bound']+=2
for k in range(10):
    # spectral r=0: profile extension is 0 even k=0 (s>0)
    # spectral r=1: lambda=0, heat=1 k=0 and 0 for k>0.
    for r,F in ((Q(0),lambda j:0),(Q(1),lambda j:0**j)):
        assert r*(F(k+1)+F(k))==F(k)
        counts['taylor_bound']+=1
# Rational compact boxes of configurations. The support occupies a
# closed interval lower/upper bound in each slot/coordinate, and true
# translated support stays strictly beyond plane. Include several
# configurations' extrema, repeated slots, no-support and no-slot cases.
for axis,plane,arity,fixture in product(range(4),(Q(-8,3),Q(0),Q(7,5)),
                                       range(6),range(4)):
    if fixture==0:
        boxes=[] # zero test support
    else:
        boxes=[]
        for point in range(fixture):
            lo=[tuple(plane+Q((j%2)+1,11)+Q((point+i)%3,7) for i in range(4)) for j in range(arity)]
            hi=[tuple(x+Q((j%3),13) for x in xrow) for j,xrow in enumerate(lo)]
            boxes.append((lo,hi))
    delta=min((x[axis]-plane for lo,_ in boxes for x in lo),default=Q(1))
    assert delta>0
    time=delta/2
    for lo,hi in boxes:
        shifted=[(tuple(x[i]-(time if i==axis else 0) for i in range(4)),
                  tuple(y[i]-(time if i==axis else 0) for i in range(4))) for x,y in zip(lo,hi)]
        for (a,b),x,y in zip(shifted,lo,hi):
            assert a[axis]>=plane+delta/2>plane
            assert all(p<=q for p,q in zip(a,b))
            assert tuple(a[i]+(time if i==axis else 0) for i in range(4))==x
            assert tuple(b[i]+(time if i==axis else 0) for i in range(4))==y
            counts['support_boxes']+=4
    counts['support_boxes']+=1
# Exact complex Gram expansion: signs and both cross terms matter.
b=sp.Matrix([1+2*sp.I,3-sp.I,1])
for n in (1,2,5,19,100):
    a=b+sp.Matrix([sp.I,1-sp.I,-2])/n
    ip=lambda x,y:(sp.conjugate(x.T)*y)[0]
    h11,h10,h01,h00=ip(a,a),ip(a,b),ip(b,a),ip(b,b)
    assert sp.simplify(ip(a-b,a-b)-(h11-h01-h10+h00))==0
    assert sp.simplify(ip(a-b,a-b)-Q(7,n*n))==0
    counts['cross_gram']+=2
# Deliberately wrong variants against nonscalar/asymmetric fixtures.
h=(0,1,4);s=Q(1,2);g=H(h);r=R(h)
t=T(h,s,2);t1=T(h,s,3);e=T(h,s,0)
mutants={
 'wrong_graph_sign':(r*(t1-t),t),
 'extra_I_in_graph':(r*(t1+2*t),t),
 'drop_power':(g*e,t),
 'negative_heat_exponent_reversed':(T(h,s,1),matrix([x*u**(-3*x) for x in h])),
 'drop_zeroth_graph_coordinate':(T(h,s,1),e),
}
for name,(a0,b0) in mutants.items():assert not eq(a0,b0),name
# factorial-free bound fails E=4, s=1, k=4 since e<3 => 4^4/e^4>256/81>1.
assert Q(4**4,3**4)>1
# Half shift, not full delta; wrong sign not restorative, max-margin
# across slots not usable for the slot attaining true min.
plane=Q(1,7);points=(plane+Q(1,12),plane+Q(3,2))
d0=min(points)-plane;dmax=max(points)-plane
assert min(x-d0 for x in points)==plane
assert min(x-dmax/2 for x in points)<plane
assert tuple(x+d0/2+d0/2 for x in points)!=points
# Wrong cross term/omit crosses produces incorrect nonzero norm even a=b.
a=b
ip=lambda x,y:(sp.conjugate(x.T)*y)[0]
assert ip(a,a)+ip(b,b)!=ip(a-b,a-b)
assert ip(a,a)-ip(a,b)+ip(b,a)+ip(b,b)!=ip(a-b,a-b)
# Analytical guards:
# D=finite support sum zero, dense in l2 (e_1 approximated by
# e_1 - average of N distant e_n), subset of all powers H=diag(n),
# but graph norm of H bounds sum; no graph core without heat invariance.
# Time E(1) preserves neither D (e1-e2 maps to unequal weights).
for N in (1,2,4,16,64,128):
    w=[Q(1)]+[Q(-1,N)]*N
    assert sum(w)==0
    assert sum((x-y)**2 for x,y in zip(w,[Q(1)]+[Q(0)]*N))==Q(1,N)
    assert sum(Q(1,n*n) for n in range(1,N+1))<=2
    counts['analytic_guard_arithmetic']+=3
assert u-u**2!=0 # E(t)(e1-e2) coefficient sum only nonzero for t>0
# Dom H^N but not Dom H^(N+1); all heat powers nevertheless bounded.
# x_n=n^-(N+1) has H^N x_n=1/n, H^(N+1)x_n=1.
for p,N in product(range(7),(1,3,16,128)):
    for n in range(1,N+1):
        x=Q(1,n**(p+1))
        assert n**p*x==Q(1,n)
        assert n**(p+1)*x==1
        counts['analytic_guard_arithmetic']+=2
# Time H=0 and spatial generator diag(n) exhibit energy-smooth
# vector x_n=1/n not in spatial domain, no joint smoothness.
for n in range(1,129):
    assert (0**0)*Q(1,n)==Q(1,n)
    assert 0*Q(1,n)==0
    assert n*Q(1,n)==1
    counts['analytic_guard_arithmetic']+=3
print('PASS exact independent heat graph/support/Gram checks:',counts)
print('PASS 11 wrong-formula/geometry/Gram mutants: five matrix, missing factorial, three shift/margin, two cross Gram')
print('Analytic guards: D smooth dense but non-core unless heat-invariant; finite power domain strict; time-smooth need not be spatial-smooth.')
