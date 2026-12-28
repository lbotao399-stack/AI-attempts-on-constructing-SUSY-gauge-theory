# Independent review of the FU01 density-range obstruction

Human operator: Guo Shaoyang. Reviewer: ChatGPT GPT-6 Astra Pro,
agent /root/fu01_conditional. The reviewer did not author or edit
obstruction.md or verify_obstruction.py. This is a distinct internal AI
review, not human refereeing or proof-kernel verification.

## Decision and exact versions

Accept the stated original-law range bounds and their limited consequence
for the lambda=0 signed-loss certificate. No unresolved mathematical
objection remains at that scope.

| Reviewed file | SHA-256 |
|---|---|
| obstruction.md | 8bc1002752194a195c201d6657470772dc546e7002116ae73df6881a21321b7f |
| verify_obstruction.py | ccd71b4b82244b35f0cd60369f6b34aa2688a6fe8b19ca621a72e3c388ea51a7 |

Input #256 is 84406798eefa2d598621201d330361614a3e9d10.
The explicitly inherited PR246/260 pins and domains agree with the main
packet. This review does not certify future publication or permission
to merge.

## Analytic checks

1. **Normalization and physical law.** The positive beta=0 reference has
   density p_c/Z_c,0 against the original product Haar. Multiplication by
   w_beta=exp(-beta S)/E exp(-beta S) gives exactly the original positive
   comparator law at beta. Consequently E(wP)=Z_beta/Z_c,beta with its
   sign retained. The normalization is not replaced by a scalar one.
   The source quotient uses the same mass, comparator and unchanged
   source radius. For the inherited P05 scalar lower bound at beta=0,
   continuity is sufficient: both compact integrals are continuous in
   beta, Z_c,0>0, and the proved positive-beta lower bound is independent
   of beta. The proof explicitly invokes this limit.

2. **Unaveraged range.** On even periods the center links
   z_mu(x)=(-1)^(sum_(nu<mu)x_nu) are periodic and give -I on every
   fundamental plaquette, including plaquettes across periodic seams.
   Adjoint links are unchanged. The gauge actions 0 and 12V are therefore
   attained at two actual fields of the same original regulator.
   Positive continuous p_c gives full reference support. By continuity,
   the ratio exp(12 beta V) is an essential-range obstruction rather than
   a fictitious probability assigned to either isolated field.

3. **Exact center integration.** Conditional on all adjoint links, their
   independent central lifts are uniform for the stated beta=0 reference:
   p_c depends only on the adjoint links. The finite center partition Q_beta
   is independent of the measurable lift choice. The factor exp(-6 beta V)
   cancels between the numerator and its actual normalizer, giving (5).
   The inherited read-six inequality gives cosh(6 beta)^V and Jensen gives
   one even for frustrated couplings. No ferromagnetic monotonicity is
   applied to a general adjoint field.

4. **The residual-range witness is a genuine SU(2) field.** I independently
   formed the two-by-two complex matrices R1=i sigma1 and
   Rj=(I+i sigma2)/sqrt(2), checked unitarity and determinant one, and
   calculated all six commutators. Exactly three half-traces are zero and
   three are one, as claimed. These constant links are periodic at every
   N and preserve the original fermion seam. No toy probability law is
   used in this construction.

5. **Character expansion and orientation count.** In the independent
   uniform-center sum, a plaquette-subset monomial survives precisely
   when every original bond occurs an even number of times. Thus the
   expansion includes all closed mod-two surfaces, including winding
   ones. For the two specified witnesses only, their couplings are
   nonnegative. Deleting three entire orientations removes 3V cosh
   factors and a subset of nonnegative monomials. Every remaining
   monomial also occurs at the flat field, giving
   Q_flat/Q_zero >= cosh(beta)^(3V). There is no missing multiplicity or
   gauge-volume factor. Continuity descends to the adjoint quotient,
   whose pushed-forward reference has full support. The essential-range
   conclusion is valid for every N>=3, not merely the tested periods.

6. **N scaling.** At beta=4 log N, cosh(beta)=(N^8+1)/(2N^4)>=N^3
   for N>=2. Hence the proven ratio is at least N^(9V). This is a bound
   on a density's essential range, not on the physical partition ratio
   or total variation.

7. **Exact failure being asserted.** Equation (10) is the lambda=0
   one-sided signed-loss bound. Substituting only the inherited
   EP>=d0=4e-19 and M<=1 gives E(P_-)<= (1-d0)/2. With a genuine
   range ratio k>=N^(9V), the resulting certified scalar lower expression
   divided by a is at most d0-(N^(9V)-1)(1-d0)/2<0.
   This does not assert that the actual signed denominator is negative,
   or that the fully optimized normalized-box dual fails. The manuscript
   correctly leaves the nonzero-lambda tail and the M-rP tail unpaid.

8. **Full-source scope.** Canonical minors are center invariant. A general
   physical clover/contact dictionary is not assumed to be. Its complete
   source envelope is instead averaged with the actual conditional
   Boltzmann weights in the displayed formula for bar M_T,beta. This
   preserves the exact same-law identity without inventing a source bound.

## Actual independent CPU commands and results

From the existing authorized checkout:

~~~sh
python3 -I -B n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/fu01_original_measure/verify_obstruction.py
~~~

Exit 0, status PASS. Observed: exact Q(sqrt(2)) group arithmetic; torus
incidence checks at N=3,4,6,8; each bond in six plaquettes; 310 closed-character
checks; 510 exact beta-factor checks; the original N=432 symbolic range
432^313456656384 after center conditioning. The odd-period control rejects
the even-period all-minus construction. No old Pfaffian certificate was run.

I also independently executed the following matrix calculation with the
existing SymPy 1.14.0 interpreter; it returned PASS and half-traces
0,0,0,1,1,1:

~~~python
import sympy as s
from itertools import combinations
I = s.eye(2)
x = s.Matrix([[0, 1], [1, 0]])
y = s.Matrix([[0, -s.I], [s.I, 0]])
u = [s.I*x] + [(I+s.I*y)/s.sqrt(2)]*3
for v in u:
    assert s.simplify(v.H*v) == I and s.simplify(v.det()) == 1
for i, j in combinations(range(4), 2):
    c = s.simplify(u[i]*u[j]*u[i].H*u[j].H)
    assert s.simplify(s.trace(c)/2) == (0 if i == 0 else 1)
~~~

Execution used /tmp/shaoyang-susy-03-venv/bin/python -I -B with this exact
code supplied through -c. These are new group/range checks; no Haar integral,
old finite positive-box example, or finite-to-thermodynamic extrapolation
is involved.
