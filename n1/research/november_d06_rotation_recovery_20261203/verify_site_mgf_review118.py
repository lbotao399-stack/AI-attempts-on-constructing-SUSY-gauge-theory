"""Independent exact tests of two-cut projector placement, Wilson modulus, spin
character tail arithmetic, and moment optimization. No physical trace law is
inferred from the finite matrix fixture."""
import sympy as s
from fractions import Fraction as F
from math import factorial
from itertools import product

# P commutes with C and k, k commutes with R, but P does NOT commute with R.
# Unlike a diagonal fixture this can detect illicit charged projections.
P=s.diag(1,0,1,0)
k=s.diag(2,2,3,3); K=k*k
R=s.diag(s.Matrix([[2,1],[1,3]]),s.Matrix([[3,-1],[-1,1]]))
J=s.Matrix([[2,0,1,0],[0,1,0,2],[0,0,1,0],[0,1,0,3]])
C=J*J.T; X=k*C*k; T=J.T*K*J; Y=J.T*k
assert P*C==C*P and P*k==k*P and R*k==k*R and R*P!=P*R
assert X==Y.T*Y and T==Y*Y.T and T*Y==Y*X
for N in range(4,10):
    original=s.trace(P*X**(N-1)*R*X*R)
    assert original>0
    for u in range(1,N-1):
        v=N-1-u
        if v<1: continue
        assert original==s.trace(X**u*P*X**v*R*X*R)
        # The projector is glued into a genuine UNMARKED cut. Two marked KRs
        # remain on either side of a separate actual C factor.
        marked=C*(K*C)**(u-1)*P*K*C*(K*C)**(v-1)*K*R*C*K*R
        assert original==s.trace(marked)
    charged=s.trace(P*X**(N-1)*R*P*X*P*R)
    # N C's and N K's, one of the latter carrying both shifts: a different law.
    wrong_onecut=s.trace(P*C*(K*C)**(N-1)*K*R**2)
    assert original!=charged
    assert original!=wrong_onecut
# Exact eigenbasis bridge restricted to the true physical P sector.
# Y*Y=X and YY*=T already prove the nonzero spectra match. Test physical trace
# at exponent N in this nontrivial example without using an eigenbasis.
for N in range(1,11):
    assert s.trace(P*T**N)==s.trace(P*X**N)

# Actual SU(2) electric half-trace, exact imaginary Cartan shifts with cosh
# and sinh supplied rationally from exp(t/2). Both signs, SU2 matrices with
# noncommuting axis and links, including negative half trace.
I=s.I
paulis=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
glist=[s.eye(2),-s.eye(2)]+[I*a for a in paulis]
glist += [(s.eye(2)*sign*3+4*I*a)/5 for sign,a in product((-1,1),paulis)]
for a,g,y in product(paulis,glist,[s.Rational(7,5),s.Rational(5,7),s.Rational(11,10)]):
    assert s.simplify(g*g.H)==s.eye(2) and s.simplify(g.det())==1
    ch=(y+1/y)/2; sh=(y-1/y)/2
    shift=ch*s.eye(2)-sh*a  # exp(i t * i sigma/2)
    q0=s.trace(g)/2
    for q1 in [s.trace(shift*g)/2, s.trace(g*shift.inv())/2]:
        assert s.simplify(s.re(q1)-ch*q0)==0
        assert abs(s.re(q1-q0))<=ch-1
# Verify exact combinatorial fraction in the high magnetic-weight argument:
# at least 1/8 substates in the m>=j/2 tail, for half-integer spins j.
for twj in range(1,1001):
    m2=range(-twj,twj+1,2)
    assert 8*sum(2*m>=twj for m in m2)>=twj+1
# Taylor coefficient lower bound for cosh, with exact truncated partial sums;
# compare independent sign average product at several orders and inputs.
for h in range(1,17):
    for x in [F(0),F(1,8),F(5),F(9,2)]:
        partial=sum(x**(2*r)/factorial(2*r) for r in range(20))
        assert partial>=x**(2*h)/factorial(2*h)
    # squared per-link factorial estimate at t=sqrt(h/beta):
    # (2h)! / (2sqrt(h/beta))^(2h) <= (h beta)^h.
    for beta in [F(4),F(48),F(2000)]:
        assert factorial(2*h)/(4*F(h)/beta)**h <= (h*beta)**h
print("PASS: exact physical end-projector trace / two-cut gluing (charged and one-cut variants fail), Y bridge, 99 actual SU2 imaginary-kernel orientations, 1000 spin-tail extents, 16 derivative orders.")
