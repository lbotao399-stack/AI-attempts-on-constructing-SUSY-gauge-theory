# Complete ordered sources and explicit full-current kernel conditioning

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Authors and distinct reviewers: ChatGPT, GPT-6 Astra Pro, `/root`,
`/root/ordered_source`, `/root/thermal_comparison`, `/root/physical_mass`.
Task `cliff40-15`, Issue 149, PR 166. Scientific input
`5e49efec45e599cbc7fc8d06a092b9505f2b8b79`; input tree
`49efbfda6f5ff7a1629b3c954b364b166fcb497c`.

The selected score--density--Haar word now has an explicit bound in
its original order, and the entire differential electric remainder
has an absolute bound with both original thermal arcs. A separate
new theorem gives a quantitative inverse bound for the complete
interacting spacetime current kernel, including zero bare mass.
The required comparison at the separated time `N/3` remains open.
The separately reviewed assessment is still `1011/25=40.44`.

## 1. The complete intervening density is retained

For both original coherent source orders, the full-transfer balanced
source is bounded by `1/sqrt(1+m)`. Inserting this bounded closure
at its actual position gives

\[
\begin{aligned}
&\left\|
\left[\partial_\beta^{(e)}\log K
 -(\partial_\beta\log\lambda_0)I\right]
\left[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right]
L_e^j\right\|\\
&\qquad\le
\frac{\sqrt6\,6^{3/2}\exp(6\pi/(1+m))}
 {\exp(3/2)\log2\sqrt{(1+m)\beta}}\|T\|_{\mathrm{kin}}.
\end{aligned}
\tag{1}
\]

The reversed order, both incoming orders, all colors and all source
spinors are included in the [complete ordered proof](source/complete_ordered_remainder_bounds.md).
It assembles the whole symmetric density remainder, pays the full
spatial sum and retains every output spinor. Its exact absolute
thermal bound is equation (15) there. The inherited source norm,
two-sided Haar identity and scalar absorption are attributed to
their original proofs rather than counted as new results.

The [full-transfer source frame](thermal/full_transfer_source_frame.md)
also gives the exact transported contact and a two-sided paired
bound on the same complete-current column. It retains charged
intermediate outputs and every coincident source contact.

## 2. A new complete spacetime current theorem

The original Wilson hopping terms give the exact operator ball

\[
\|(m+4)I-D_W(m)\|\le4.
\tag{2}
\]

Its inverse ball, the actual positive Pfaffian orientation at
nonnegative mass, the full Majorana source sign and the original
spatial reflection prove

\[
\left\|
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C
 \right]_{x,y}^{-1}-(m+4)I
\right\|\le4,
\quad0\le m\le\frac1{2592}.
\tag{3}
\]

The proof at zero mass uses complete polynomial minors, with no
background inverse on a singular field. See the
[full-kernel theorem](physical/full_spacetime_current_coercivity.md).

The new [conditional clover calculation](contact/explicit_full_current_inverse_bound.md)
then bounds the contact itself. Each original conditional Pfaffian
has single-link degree at most 24. The inherited conditional angular
Haar theorem controls cancellation of all four leaves in each full
three-color clover. Integrating the sublevel bound for each plane
and summing all six gives

\[
\boxed{
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
\ge\frac3{\exp(1)\pi\,2^{31}49^4\beta},
\quad0\le m\le\frac1{2592},\quad\beta\ge4.}
\tag{4}
\]

No independence between planes is assumed. Every link, source,
occupation, clover leaf and original spinor remains. Combining
(3)--(4), at the required `beta=4 log N`, proves

\[
\boxed{
\left\|
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_0 C
 \right]_{x,y}^{-1}\right\|
\le\frac{\exp(1)\pi\,2^{36}49^4\log N}{3}.}
\tag{5}
\]

This is a bound on the complete original lattice current matrix,
including its contact part. It is uniform over the required cutoff
family, with the displayed dependence on beta. It is a theta-zero
statement. It does not extend positive background Pfaffians to
negative bare mass or infer a continuum inverse kernel.

## 3. The unresolved physical normalization

The original two-step marked current satisfies

\[
N^3Z_Nc_2(t)
=\sum_a\left\|
 T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
 \right\|_2^2,
\qquad t=N/3.
\tag{6}
\]

Dividing the squared complete differential-remainder bound by (6)
leaves

\[
\frac{1119744N^3\exp(12\pi/(1+m))}{1+m}
\left[\frac1{\exp(1)\beta}
 +\frac{\sqrt2}{\exp(3/2)\beta^{3/2}\log2}\right]^2
\frac{\|T\|_{\mathrm{kin}}^2
 \operatorname{Tr}_{\mathrm{phys}}T^{N-2}}
 {Z_Nc_2(t)}.
\tag{7}
\]

The contact lower bound in (4) and the inverse-kernel bound in (5)
do not give a lower bound for the separated entry in (6). The
coincident canonical frame likewise does not remove the intervening
thermal power. Thus (7) is an explicit bound but is not a proved
vanishing physical comparison. Neither original numerator sign nor
admissible tuned masses follow.

The [distinct acceptance audit](source/whole_packet_acceptance_review.md)
applies the unchanged map 1.5 criteria and explicitly reviews the
standing authorization to refine credit. The supported result is

\[
\frac{1011}{25}+0=40.44,
\qquad \frac{81}{2}-\frac{1011}{25}=\frac3{50}.
\tag{8}
\]

The ledger, criteria, weights and both canonical assessments are
unchanged. This packet does not prove the requested
`g_N^2=1/log N`, `delta_N(m_N)!=0`,
`N mathfrak m_N(m_N,g_N)->0` construction.

## 4. Distinct reviews and exact verification

| Proof | Distinct analytic review | New exact mathematical groups |
|---|---|---:|
| Complete ordered remainder | [Thermal review](thermal/review_ordered_remainder.md) | 6 |
| Full-transfer source frame | [Root review](review_source_frame.md) | 2 |
| Complete spacetime kernel | [Ordered-source review](source/review_full_spacetime_current_coercivity.md) | 4 |
| Explicit full contact and inverse bound | [Thermal review](thermal/review_explicit_current_inverse_bound.md) | 3 |

All `6+2+4+3=15` exact groups passed on the final packet bytes.
The checks cover noncommutative source orders, complete color and
spinor factors, both thermal exponents, full Fock contacts, the
inverse disk identities, all 24 clover leaf words and six distinct
variable-link incidences, quaternion geometry and every stated
constant. Immutable input-pin checks and repeat executions are
not additional mathematical groups.

From the repository root:

```sh
python n1/research/cliff40_20261126/15/b08_ordered_current_20261129/source/verify_ordered_remainder_algebra.py
python n1/research/cliff40_20261126/15/b08_ordered_current_20261129/thermal/verify_source_frame.py
python n1/research/cliff40_20261126/15/b08_ordered_current_20261129/physical/verify_full_spacetime_current_coercivity.py
python n1/research/cliff40_20261126/15/b08_ordered_current_20261129/physical/verify_all_plane_contact_geometry.py
```

No full interacting `N=36` integral was executed. No new Lean
declaration or formal theorem was built. Analytic review is by
separately tasked AI reviewers, not external or human verification.
Hosted bookkeeping validation is distinct from these scientific
checks and is reported against the actual submitted head and its
observed checkout in PR 166. The [verification manifest](verification_manifest.json)
binds the new file hashes and unchanged canonical input blobs.
