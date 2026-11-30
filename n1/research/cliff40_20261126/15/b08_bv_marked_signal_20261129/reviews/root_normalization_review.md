# Distinct review: original character remainder at the actual current cut

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Input PR #232, `836b6f54e8a21c5478d0f681924a3e88bb29420b`,
tree `ed039a5f4a882427ef795901318e3c2a57ae36ca`.
This is a separately attributed internal AI review, not external
human refereeing or milestone acceptance by a maintainer.

**Decision: accept the stated local kernel estimate and its explicit
whole-product limitation; zero new milestone credit.** The reviewer
read the complete proof, its three original sources and the author
verifier, independently reconstructed the inequalities below, and
replayed the frozen author calculation without writing a receipt.
The accompanying record binds the reviewed bytes.

## Mathematical checks

The complete Bessel series gives the exact factorial inequality
\((l+k)!\ge l!(l+1)^k\) for every \(k\ge0\). With
\(l!>(l/3)^l\), \(l\ge16\beta-1\ge63\beta/4\), and
\(I_1(\beta)>\beta/2\), it follows that

\[
\frac{I_l(\beta)}{I_1(\beta)}
<\frac12\exp\!\left[-\left(\frac{63}2-\frac1{63}\right)\beta\right],
\qquad
\frac{63}2-\frac1{63}-31=\frac{61}{126}>0.
\]

Thus the strict logarithmic gap \(31\beta\) holds at both
boundary orders and at every larger order for \(\beta\ge4\).
This does not enlarge the prescribed \(J=\lceil16\beta\rceil-2\).
The proof keeps all terms of the positive series through a valid
upper sum; its finite checks are not used as an all-order proof.

On every complete link representation, the relative half-kernel
remainder is zero or one according to the exact original finite
kernel coefficient. The displayed form inequality follows directly
from that coefficient and the gap. All matrix entries and all source
coefficients remain. The bounded extension is defined on the full
input space, and the actual current column is in the stated
\(K_e^{1/2}\) range because its left transfer exponent is at least
four. No inverse finite transfer is introduced.

The actual moment used is the same kinetic-centered complete-current
column, transformed by the common polar unitary. The inherited
logarithmic form order and the complete normalization bound give
\(2^{45}N^3[1+\log(1+\beta)]\). Exact translation and cubic
covariance of the full four-spinor square sum divide it by
\(3N^3\), yielding the coefficient \(2^{45}/93\) after the
gap. The divisor remains \(N^3Z_Nc_2(t)\); no vacuum estimate,
character current, or source-changed column occurs.

For the entire spatial product, one omitted label costs only one
gap. The available extensive first moment therefore gives

\[
\min\!\left\{1,
\frac{2^{45}N^3}{31\beta_N}[1+\log(1+\beta_N)]\right\}=1,
\qquad\beta_N=4\log N,
\]

since its second entry is strictly larger than
\(2^{45}N^2/124>1\). This is a statement about the upper-budget
expression, not a lower bound for the physical error. The proof
correctly refuses to infer a complete-current margin from it.

## Scope and executed replay

The reviewed result gives a local relative norm tending to zero
on the original family, uniformly in the original mass cap. The
intervening complete density/source, the two electric boundary
characters, both endpoint orderings, every contact and the complete
spatial source sum remain separate obligations. Both thermal arcs
and the independent numerator histories remain. The singular-chart
Pfaffian polynomial and physical normalization are unchanged.

The frozen author verifier passed under `python -I -B`: one primary
mathematical method group and three immutable source checks. This
review adds no primary group and no evaluated physical gauge
integral. It supplies no numerator endpoint sign, no electric-origin
exclusion on the possible-zero set, no determinant margin and no
original admissible small-ratio sequence. The reviewed score remains
\(1011/25=40.44\); Ward and the ledger remain unchanged.
