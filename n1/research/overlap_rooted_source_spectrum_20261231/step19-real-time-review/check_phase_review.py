"""Exact rotated-matrix weighted-phase, range-extension and covariance checks.
A real formal phase variable u represents exp(i theta). Laurent algebra
does not require a numerical approximation or sampled eigenvector solve.
This tests finite algebra and the signs only, not infinite Hilbert closure.
"""
import sympy as s
from itertools import product
from fractions import Fraction as Q
u,v,z=s.symbols('u v z',nonzero=True)
I=s.eye(3)
S=s.Matrix([[s.Rational(3,5), -s.Rational(4,5),0],
            [s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])*s.Matrix([[1,0,0],
            [0,s.Rational(5,13),-s.Rational(12,13)],[0,s.Rational(12,13),s.Rational(5,13)]])
def exact(a,b):return all(s.expand(x)==0 for x in a-b)
def diag(xs):return S*s.diag(*xs)*S.T
def st(A):
    # Laurent variables u and v are unit-circle phases; z is positive real.
    return A.T.applyfunc(lambda f:f.xreplace({u:1/u,v:1/v}))
assert exact(S.T*S,I)
def H(h):return diag(h)
def R(h):return diag([s.Rational(1,1+k) for k in h])
def U(h,t):return diag([u**(t*k) for k in h])
def X(h,t):
    return diag([u**(t*k)*s.Rational(1,1+k) for k in h])
def E(h,t):return diag([z**(t*k) for k in h])
counts={'weighted_star':0,'range':0,'unitary':0,'phase_product':0,'group_product':0,'space_time':0}
times=(-3,-1,0,2,4)
for h in product((0,1,3),repeat=3):
    r=R(h)
    # Transverse diagonal phases commute with this same spectral carrier.
    V=diag([v, v**2, 1])
    for t in times:
        x=X(h,t);k=U(h,t)
        assert exact(st(x)*x,r*r)
        counts['weighted_star']+=1
        assert exact(k*r,x) and exact(x*r,r*x)
        counts['range']+=2
        assert exact(st(k),U(h,-t)) and exact(st(k)*k,I) and exact(k*st(k),I)
        counts['unitary']+=3
        assert exact(k*V,V*k) and exact(k*E(h,2),E(h,2)*k)
        counts['space_time']+=2
        for q in times:
            a=X(h,q)
            assert exact(x*a,r*X(h,t+q))
            counts['phase_product']+=1
            # exactly the dense-ran-R^2 algebra, without division by R
            assert exact(U(h,t+q)*r*r,k*U(h,q)*r*r)
            counts['group_product']+=1
# Genuine non-diagonal transverse mixing on degenerate energy subspace.
h=(0,3,3);r=R(h)
V=S*s.Matrix([[1,0,0],[0,s.Rational(3,5),-s.Rational(4,5)],[0,s.Rational(4,5),s.Rational(3,5)]])*S.T
assert exact(st(V)*V,I)
for t in times:
    assert exact(V*U(h,t),U(h,t)*V)
    assert exact(V*r,r*V)
    counts['space_time']+=2
# Boundary guard: for h_n=n, r_n=(n+1)^-1 and theta_n=pi/n,
# exp(i theta_n n)=-1 independently of n while theta_n→0. The
# naked phase cannot be jointly continuous at (0,0); weighted norm
# shrinks to 0. U has strong continuity, not uniform norm continuity.
for n in (1,2,3,8,32,128,512,1024):
    r=Q(1,n+1);t=Q(1,n)
    assert t*(1/r-1)==1
    assert 2*r==Q(2,n+1)
counts['boundary_paths']=8
# Wrong formulas/stronger assertions that a finite test must discriminate:
h=(0,1,3); r=R(h); x=X(h,2); k=U(h,2)
noncommuting=S*s.Matrix([[0,1,0],[1,0,0],[0,0,1]])*S.T
mutants={
 'drop_range_weight':(k*r,k),
 'duplicate_range_weight':(k*r*r,x),
 'phase_multiplication_omits_R':(X(h,2)*X(h,-1),X(h,1)),
 'wrong_phase_sign':(X(h,2),X(h,-2)),
 'wrong_reciprocal_minus_one':(u**2*X(h,2),X(h,2)),
 'adjoint_without_conjugation':(k.T,U(h,-2)),
 'noninverse_positive_time':(k*k,I),
 'transverse_noncommuting_energy':(k*noncommuting,noncommuting*k),
}
for name,(a,b) in mutants.items():assert not exact(a,b),name
print('PASS exact Laurent-symbolic rotated matrix checks:',counts)
print('PASS',len(mutants),'mutants:',', '.join(mutants))
print('Analytic boundary: ||U(pi/n)e_n-e_n||=2; ||X(pi/n)e_n-X(0)e_n||=2/(n+1).')
