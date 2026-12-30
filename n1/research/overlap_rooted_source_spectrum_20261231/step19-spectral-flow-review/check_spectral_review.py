"""Independent exact symbolic fixtures, not numerical spectrum proofs.

z=exp(-1/6) is a positive formal base. Integer nonnegative energies and
times with denominator dividing 6 give polynomial operator entries. 
Use the same generator relation from the original average A and edge B,
not an independent test that presupposes H from the heat formula.
"""
from itertools import product
from fractions import Fraction
import sympy as s
z=s.symbols('z', positive=True)
I=s.eye(3)
Q=s.Matrix([[s.Rational(3,5),-s.Rational(4,5),0],
            [s.Rational(4,5),s.Rational(3,5),0],
            [0,0,1]])*s.Matrix([[1,0,0],
            [0,s.Rational(5,13),-s.Rational(12,13)],
            [0,s.Rational(12,13),s.Rational(5,13)]])
def exact(A,B): return all(s.expand(x)==0 for x in A-B)
assert exact(Q.T*Q,I)
def M(xs):return Q*s.diag(*xs)*Q.T
def E(h,t):
    e=[6*Fraction(t)*x for x in h]
    assert all(k.denominator==1 and k>=0 for k in e)
    return M([z**int(k) for k in e])
counts={'average_graph':0,'fraction_power':0,'heat_composition':0,'semigroup':0}
times=[Fraction(k,6) for k in (1,2,3,5,6,7,11,12)]
for h in product((0,1,3),repeat=3):
    E1=E(h,1)
    # Original vector average integrates e^(-(1+h)t) exactly; edge has exp(-1)=z^6.
    A=M([ (1-z**(6*(1+x)))/(1+x) for x in h ])
    B=I-z**6*E1
    R=M([s.Rational(1,1+x) for x in h])
    H=M(h)
    for a,b in [(A,R*B),(A*R,R*A),((H+I)*A,B), (A*(H+I),B),
                ((H+I)*R,I),(R*(H+I),I),(H*A,B-A),(A*H,B-A)]:
        assert exact(a,b)
        counts['average_graph']+=1
    for t in times:
        frac=Fraction(t)
        assert exact(E(h,t)**frac.denominator,E1**frac.numerator)
        counts['fraction_power']+=1
        # Recover integer exponents from the resolvent eigenvalue,
        # using h=r^-1-1, and compare actual heat matrices.
        ratios=[s.Rational(1,1+x) for x in h]
        assert exact(E(h,t),M([z**(6*s.Rational(frac.numerator,frac.denominator)*(1/r-1)) for r in ratios]))
        counts['heat_composition']+=1
        assert exact(E(h,t)*E(h,Fraction(1,6)),E(h,t+Fraction(1,6)))
        counts['semigroup']+=1
# Counterexamples to common wrong formulas use nonscalar rotated generator.
h=(0,1,3)
H=M(h); E1=E(h,1)
B=I-z**6*E1
R=M([s.Rational(1,1+x) for x in h])
A=M([(1-z**(6*(1+x)))/(1+x) for x in h])
mutants={
 'drop_edge_in_A':(A,R), 'edge_omits_exp_minus_one':(A,R*(I-E1)),
 'edge_wrong_plus':(A,R*(I+z**6*E1)), 'inverse_generator_sign':(H*A,A-B),
 'swap_inverse_profile_sign':(E(h,1),M([z**(-6*x) for x in h])),
 'incorrect_unweighted_average':(A,M([1,s.Integer(1)-z**6,(1-z**18)/3])),
 'fraction_m_n_swapped':(E(h,Fraction(1,2))**2,E1**4),
}
for name,(a,b) in mutants.items():assert not exact(a,b),name
# Spectral boundary: at lambda=n→∞, R_n→0 and E(1)_n→0,
# but R_n>0 (injective), range dense (finite support belongs).
# Along t=1/n, E(t)_n=e^-1, so ||E(t)-I||>=1-e^-1:
# operator-norm continuity at 0 cannot be inferred from strong continuity.
for n in [1,2,3,8,32,128,512,1024]:
    r=Fraction(1,n+1);t=Fraction(1,n)
    assert 0<r<=1
    assert (1-Fraction(1,r))*t==-1
    # Actual heat exponent remains fixed, while t→0 and r→0:
    # illustrates the nonuniformity at the joint endpoint (0,0).
    assert 1-r>0
counts['zero_endpoint_samples']=8
print('PASS exact symbolic rotated diagonal matrix/endpoint checks:',counts)
print('PASS',len(mutants),'wrong-formula mutants rejected:',', '.join(mutants))
print('Analytic scope: diag(n) on ell2 gives R_n=1/(n+1), dense injective R, zero in spectrum, and no operator-norm convergence at t=0.')
