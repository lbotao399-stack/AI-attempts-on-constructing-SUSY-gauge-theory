"""Independent rational and algebraic controls for the R120 angular resultant lemma.
Finite directions below test quaternion drift/multiplication only, not the actual continuous law."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, comb
import sympy as s

a,b,c,d=s.symbols('a b c d',real=True)
# Right multiplication R by quaternion (a,b,c,d) in scalar-first convention.
R=s.Matrix([[a,-b,-c,-d],[b,a,d,-c],[c,-d,a,b],[d,c,-b,a]])
assert (R.T*R-(a*a+b*b+c*c+d*d)*s.eye(4)).applyfunc(s.expand)==s.zeros(4)
assert (R*R.T-(a*a+b*b+c*c+d*d)*s.eye(4)).applyfunc(s.expand)==s.zeros(4)

# Exact noncommuting product drift and martingale second moment for independent
# finite isotropically centered quaternion fixtures; opposite signs ensure radial mean.
# q_j are genuine unit quaternion components, not measurements of the actual Levy law.
basis=[s.eye(4)[:,i] for i in range(4)]; ID=basis[0]
params=[(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(8,17),Q(15,17))]
dist=[]
for w,r in params:
    letter=[s.Rational(w)*ID+sign*s.Rational(r)*axis for axis in basis[1:] for sign in [-1,1]]
    assert sum(letter,s.zeros(4,1))/len(letter)==s.Rational(w)*ID
    dist.append(letter)
def right(g):
    return R.subs(dict(zip([a,b,c,d],g)))
means=[];count=0
for n in range(1,4):
    words=list(product(*dist[:n]))
    target=s.prod(s.Rational(p[0]) for p in params[:n])
    acc=s.zeros(4,1); var=0
    for word in words:
        h=ID
        for g in word:
            h=right(h)*g
            assert h.dot(h)==1
            count+=1
        acc+=h
        diff=h-target*ID
        var+=diff.dot(diff)
    assert acc/len(words)==target*ID
    assert var/len(words)==1-target**2

# Projection moments from integration of uniform cosine in [-1,1].
# Verify all normalized projection-even coefficients in generating function
# [(1-q²)^-1/2 + 2 asin(q)/q]/3 using an independent binomial recurrence.
C=Q(1)
for h in range(80):
    M=(2*h+3)*factorial(2*h)*Q(comb(2*h,h),4**h)
    exact=M/Q(3*(2*h+1)*factorial(2*h))
    assert exact==(C+2*C/Q(2*h+1))/3
    C*=Q(2*h+1,2*h+2)

# Sharper q0 fixed projection limit. Finite strict rational inequalities
# (sine alternating lower, exp positive lower) are all that is needed.
q0=Q(19,20); a0=Q(199,200); r0=Q(43,100)
xs=Q(12533,10000); xb=Q(62449,10000)
sinlo=sum((-1)**j*xs**(2*j+1)/factorial(2*j+1) for j in range(6))
assert sinlo>q0 and xb*xb<39
mp_hi=(20/xb+2*xs/q0)/3
exp_lo=sum(Q(2,3)**i/factorial(i) for i in range(8))
assert mp_hi<exp_lo
assert Q(1)+Q(11,10)*q0*q0<2
assert sum(Q(7,10)**i/factorial(i) for i in range(5))>2

# Far rate >3/8 and near quadratic price, both using tight scalar mgf
# at q0 where stated, otherwise the author's Gaussian bound. Check every
# rational grid point as well as the endpoint-concavity proof inequalities.
checks=0
for D,C1,logm in [
 (40,2*Q(101,100)**2,Q(11,10)*q0*q0),
 (40,2*Q(101,100)**3,Q(11,10)*q0*q0),
 (24,2*Q(101,100)**2,Q(7,10)),
 (28,2*Q(101,100)**3,Q(7,10)),
 (23,2*Q(101,100)**2,Q(2,3)),
 (27,2*Q(101,100)**3,Q(2,3))
]:
    B=Q(11,10*D);rstar=2*B*q0/a0
    assert a0*a0/(4*B)>C1
    assert 0<rstar<r0
    assert logm<=Q(11,10)*q0*q0
    assert a0*q0*r0-logm/D>Q(3,8)
    for r in [rstar,r0]:
        assert a0*q0*r-logm/D-C1*r*r>0
    for j in range(431):
        r=Q(j,1000)
        cost=a0*a0*r*r/(4*B) if r<=rstar else a0*q0*r-logm/D
        assert cost>=C1*r*r
        checks+=1
print(f"PASS 2 exact quaternion orthogonality identities, {count} finite noncommuting fixture product/norm steps with exact drift/variance, 80 independent spherical projection series coefficients, 6 whole-interval endpoint guards and {checks} rational tail-grid tests")
