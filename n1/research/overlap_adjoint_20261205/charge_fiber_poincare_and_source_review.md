# Distinct review of complete charge-fiber mixing and source control

Issue #305; 5 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, /root/vacuum_margin.
The reviewer did not author the proof or checker. This separately tasked
internal AI review includes an independent exact replay; it is not external
human refereeing or formal verification.

| Reviewed file | SHA-256 |
|---|---|
| [Proof](charge_fiber_poincare_and_source_control.md) | a8d495413df4cb4a073eba2faccdab74e1be48b060935cd3ef822864da6fe11e |
| [Checker](check_charge_fiber_poincare.py) | 97ac10242a1cbd9745fbca234d76df1201b107628d9f277884c7a501a1f349a9 |

## Original orbit and preserved physical means

I checked the nested-tree argument against
[fixed_block_data_charge_insertion.md](fixed_block_data_charge_insertion.md).
The entire width-\(L\) transport tree contains the trees of all its
width-three children. The insertion changes only edges outside those
trees and the preserved coarse grid edges. Therefore \(Q_3\), \(Q_b\)
on the stated terminal widths, and \(R=Q_bQ_3^*\) really are unchanged.
The result concerns the original full matrices; no fermion coordinates
are removed. The original thermal seam also remains.

The lower action increment follows from
[cubical_index_action.md](cubical_index_action.md), whose energy is the
same \(E=S_W/4\) as in the conditional density. On the compact index-four
template it gives \(E\ge9\pi^2/5\). The affected plaquettes are a fixed
finite set inside the activation buffer. Continuity on sufficiently
small raw-link balls therefore gives equation (3) uniformly in every
other disjoint charge assignment. This is an increment bound near that
template, not a subtraction of two unrelated global index bounds.
The positive collar ratios and the full trace-norm Pfaffian comparison
then give both conditional odds in equation (6).

## Mixing constant on every retained state

The changed supports have separation at least \(3^aLk/2\). I checked
the complete four-dimensional shell count and its sum:

\[
(2k+1)^4-(2k-1)^4=64k^3+16k,
\qquad
64\frac{13}{4}\,16+16\cdot4=3392.
\]

The symmetric mixed-log bound controls both influence row and column
sums even though the conditional probabilities need not be symmetric.
The logistic derivative can be bounded throughout each interpolation
interval by either \(1/4\) or the upper endpoint odds. Equation (12)
therefore gives influence sums at most \(1/2\).

The common-update coupling then contracts the coordinate oscillation
of every nonconstant heat-bath eigenfunction at rate at least \(1/2\).
Reversibility identifies its exact Dirichlet form with the conditional
binary variances, proving the Poincare constant two. The proof includes
all \(2^M\) states and the empty-orbit case. Its rare-success estimate
is in the same conditional law. In particular

\[
N^4e^{-(9\pi^2/5-\epsilon)(3/\pi^2)\log N}
=N^{-7/5+3\epsilon/\pi^2};
\]

the stated range \(\epsilon<7\pi^2/15\) is correct. This explicit
coupling example is not treated as an already matched physical running law.

## Full Gaussian and all source degrees

The original circle identity gives
\(\operatorname{Re}S\ge2S^*S\), hence \(\|S\|\le1/2\) by the full
quadratic-form inequality. Because \(Q_3\) is fixed, both complete
endpoint inverses in the resolvent identity are bounded by 156.
Thus the trace-norm change is bounded by

\[
156^2\|\Delta_iD_m\|_1=24336\|\Delta_iD_m\|_1.
\]

The first Gaussian carries \(3^{-6(N/3)^4}\), mean
\(\sqrt{3/b}\,R\), and remaining physical contact \((b-3)/(2b)\).
The full terminal top-word formula, including its continuous \(b=3\)
endpoint, follows with these exact factors. For every ordered even
source degree the contact sum is

\[
\sum_{j=0}^{k}\binom{k}{j}
\left(\frac{b-3}{2b}\right)^j
\left(\frac2b\right)^{k-j}
=\left(\frac{b+1}{2b}\right)^k.
\]

The Pfaffian-minor estimates calculate the original saturated
coefficients of the complete Gaussian. They do not replace it by a
smaller physical field. The derivative bound uses the full cofactor
norm and extends polynomially to singular matrices. Its factor is
exactly \(\|\Delta_iS\|_1\), because
\(\frac12(3/2)^{-1}3=1\).
Consequently the variance integer in equation (23) is

\[
2\cdot156^4=1184481792.
\]

Both the original vacuum coefficient and topological saturation remain
included. A varying gauge spectator pays its actual oscillation.

## Residual normalization and verdict

The adjacent-charge comparison counts each upward edge exactly once
from its lower endpoint and \(k+1\) times at its upper level. Its
factor \((M-k)/(k+1)\) is correct. It compares probabilities in the
positive first-lift law.

The original source normalization still has the exact residual divisor
\(\mathbb E\operatorname{Pf}(CS)\). At zero mass this retains the
conditional neutral-sector expectation of the entire residual Pfaffian,
including accidental small quartets. Charge-count mixing does not
lower-bound that expectation. The proof explicitly retains this
distinction and the continuous exterior integration.

Independent execution passed every recorded check: 38 shell/margin
identities, 24 conditional-odds checks, six influence entries, seven
positive exact LDL pivots for the full Poincare form, four Dirichlet
identities, three charge-count edge identities and 65 complete-contact
binomials.

**Verdict:** accept equations (3), (6)–(14), and (20)–(25) at their stated
conditional original-law scope, together with the complete residual
identity. This is a positive new mixing/source supplier. It does not
close C14, C15 or C18, and no score increment follows from the remaining
uncontrolled residual normalization.

Signed: ChatGPT GPT-6 Astra Pro, /root/vacuum_margin.
