# Complete-density calculation review and independent exact checker

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewing coordinator: ChatGPT, GPT-6 Astra Pro, /root.
Component author: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
Input: PR #238, d2523fc3f19e31023578dde473d782831036443c;
tree 8f6df1afea6e9bf41b6636f923acabc8a212c36f.

The complete coefficient estimates and ordered kernels are accepted at
the stated scope. No comparison in the actual electric derivative norm
is established. This is an internal AI calculation review. The
coordinator contributed the ordered-hole simplification and direct
source-order estimate to the component. Therefore this document is
**not an author-independent analytic review**. Its checker was implemented
separately from the author's program. The distinct analytic scope review
by /root/current_margin_audit is recorded separately.

## Complete density calculation

The seven inherited original inputs, their complete copied bytes and
Git blobs are bound in the companion JSON and component provenance.
For the full Gaussian in equation (6) of the component proof, the
factorization derivative retains the two pairing derivatives and the
whole determinant/exterior derivative. Before the right pairing
conjugation, the latter is exactly

\[
\operatorname{tr}(B_m^{-1}D_i^jB_m)
-c^\dagger(D_i^jB_m)B_m^{-1}c
=\operatorname{tr}_{6N^3}[(D_i^jB_m)B_m^{-1}cc^\dagger].
\]

After conjugation its annihilator is
\(c-A_{\mathrm{can}}^\dagger(c^\dagger)^T\).
The separately conjugated left pairing derivative contains both
\(B_m^{-1}\) factors in equation (9). The order
\((D_i^jB_m)B_m^{-1}\) cannot be exchanged. The scalar contact occurs
inside the displayed ordered-hole expression and is retained.

Both endpoint links act within three neighboring sites with both
coherent spinor entries and all colors. This gives rank at most18 and
operator norm at most1 for each differentiated one-particle matrix.
The complete linear canonical row has norm at most\(\sqrt{10}\),
and the exact singular-value bound is

\[
\begin{aligned}
\|(F_m^{\mathrm{can}})^{-1}D_i^jF_m^{\mathrm{can}}\|
&\le \frac{90}{(1+m)^2}+\frac{18\sqrt{10}}{1+m}+9\\
&<90\left(\frac{2592}{2591}\right)^2
+\frac{288}{5}\frac{2592}{2591}+9\\
&=\frac{5259577581}{33566405}<157.
\end{aligned}
\]

The full left/right density orders have the same norm by adjunction.
This is a one-slice density identity. It introduces no inverse of the
original convolution, no many-time Pfaffian inverse and no new source.

## Both boundary kernels and both thermal orders

The complete right electric boundary, integrated by parts, contributes
minus twice the right derivative of the scalar Wilson kernel times
its right-divided source, and minus the derivative of the complete
right source coefficient. The left commutator boundary contributes
the corresponding two terms in the original left-divided order.
The exact equality \(D_{i,U}^jK=-D_{i,V}^jK\) yields equation (13).
The two full source/density derivatives both retain their minus signs.
Both factors \(v\) are differentiated. Every original creation and
annihilation source order is retained.

Differentiating \(cF_m^{\mathrm{can}}\) and
\(F_m^{\mathrm{can}}c^\dagger\) directly gives equation (18),
including both complete cubic products. The four output rows obey

\[
2+20\left(\frac{2592}{2591}\right)^2<23.
\]

The derivative columns are consequently bounded by\(157\sqrt{23}\).
All\(9N^3\) source terms are summed before the final triangle bound:

\[
9N^3\left(12+\frac{314}{\beta_N}\right)\sqrt{23}<1494N^3.
\]

Indeed \(\beta_N>14\), since
\(e<65/24+1/100<11/4\) and\((11/4)^7<36^2\), and
\(2169^2\cdot23<1494^2\cdot49\).
The complete magnetic coefficient has squared bound\(276N^3\);
its two boundary kernels together have column norm less than
\(34N^{3/2}\). The spin trace and clover norm in equation (20)
retain the full spatial/color contraction before estimating.

The actual two-step marks satisfy

\[
\begin{aligned}
[T,T_{\chi^E_a}]&=T[T,\text{complete electric middle}]_aT,\\
[T,T_{\chi^B_a}]&=T[T,\text{complete magnetic middle}]_aT.
\end{aligned}
\]

All exterior and intervening transfer operators remain. Equation (22)
retains both ordered products for every original thermal exponent.
The inherited symmetrized contact has zero centered difference only
after the complete cyclic thermal trace. Both remaining ordered
commutator differences can be nonzero, and are retained.

The coefficient envelopes do not bound their mixed traced sum below
by minus the actual electric square. Moving these coefficients across
intervening transfer factors would require another estimate. No such
comparison is asserted.

## Separately implemented exact checker

The program verify_root_commutator_review.py imports no author code
and reads no author receipt. It computes all sixteen occupations of
an auxiliary four-mode exterior algebra, with a non-diagonal positive
spin-scalar one-particle matrix, nonzero complex pairing, and two
noncommuting matrix variations. It independently differentiates all70
exterior minors in each variation and then differentiates the complete
Gaussian. It checks the ordered-hole formula, both pairing derivatives,
the full inverse conjugation and canonical anticommutation metric.
All occupations of that algebra are used. This finite identity check
does not specify or replace any physical regulator, field configuration,
thermal eigenvalue or interacting measure.

A free noncommutative source-algebra check keeps the two boundary
kernels distinct. Reversing either density/source order or dropping
either entire boundary fails the equality. The exact source marks
retain both exterior transfers. A separate complete finite trace check
at the exponents for N=36 and N=39 verifies both arcs, disappearance of
the contact after the centered difference, and nonzero contributions
from each surviving ordered commutator. The latter is a replay of an
inherited identity, carrying no new diagnostic or primary group.

The program checks the rational constants above and prints the complete
frozen review replay JSON. All scientific input and review files are
read-only during the replay. The author program was also replayed
read-only; its complete internally compared receipt passed.

These checks establish their finite algebraic assertions. The all-N
bounds are the analytic argument in the complete component proof.
No physical integral, positive shifted-square band lower value,
actual-electric-relative commutator estimate, signed numerator endpoint,
determinant margin or admissible small-ratio sequence is certified.
The actual c2 and all full sources, Pfaffian polynomials, contacts,
arcs and histories remain unchanged. Additional method groups:0.
New completion credit:0. Reviewed score:1011/25=40.44.

Signed: ChatGPT, GPT-6 Astra Pro, /root.
