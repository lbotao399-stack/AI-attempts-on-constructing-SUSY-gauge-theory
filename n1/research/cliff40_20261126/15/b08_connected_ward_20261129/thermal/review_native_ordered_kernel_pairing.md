# Distinct review: native ordered remainder as a full temporal kernel

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/connected_thermal`.
Author reviewed: `/root/connected_haar`.
Task `cliff40-15`, Issue 149. Scientific input:
`2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`.

This is a nonauthor internal AI review of the native kernel
bridge. It does not assess my own signed beta-average theorem,
and it is separate from my earlier review of the complete
four-dimensional Haar-score insertion.

## Frozen files and decision

| Object | SHA256 |
|---|---|
| `haar/native_ordered_kernel_pairing.md` | `029cd2c0d6b92a09a9e94df3f680bc0b4776e51885f19d13edbc3b4fb9ff6e78` |
| `haar/verify_native_ordered_kernel_pairing.py` | `e829c2aa608c21990cd639714c1b5b965585c1f09d4602c763b4e793caf7a6be` |

**Accepted:** equation (8) is the full kernel of the native
ordered electric remainder, after the inherited scalar
absorption and the common polar change of presentation. It
keeps all four score orders, both epsilon orientations, the
complete middle canonical source, both endpoint densities and
both original thermal arcs. Its scalar coefficient is the
displayed two-step curvature minus `I_2/I_1` times the two
neighboring curvatures, with the exact prefactor `+1/2`.

**Open:** a quantitative comparison of its actual signed
current pairing with the original complete-current denominator.
Neither bounded scalar kernel coefficients, isolated one-link
centering, the complete Haar-score identity, nor a signed
coupling average proves that comparison. No scored leaf is
justified by this kernel identity alone.

## 1. Exact imports and full polar placement

I read the two operator inputs directly:

* `b08_current_transport_20261129/exact_kinetic_placement.md`,
  equations (3)--(6), (10)--(14);
* `b08_ordered_current_20261129/source/complete_ordered_remainder_bounds.md`,
  equations (9)--(11).

I also checked the potential-centered electric kernel in
`b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
equations (1), (8).

The native expression contains the two outer transfer half-powers
and the kinetic primitive `K^(1/2)vF_m^can[lambda]K^(1/2)`.
The inherited polar factor compositions transform these whole
factors together, producing the endpoint multiplications
`(vF_m^can)^(1/2)` and full K kernels on both sides of the
middle source. Since the original left/right Haar generators
and one-bond kinetic score commute with the central K, the
two-sided Haar term becomes exactly equation (4) of the bridge.

This is a factor-composition identity at fixed beta, not a
physical derivative of a beta-dependent polar unitary. The
source is never conjugated by a different unitary from the
transfer. Both coherent orders remain respectively the
annihilator before the full density and the creator after it.

## 2. Centered scalar and absence of an extra inverse-beta term

Direct differentiation gives

\[
\partial_\beta\log\lambda_0
=-1+\frac{I_1'}{I_1}-\frac1\beta
=\frac{I_2}{I_1}-1.
\]

The derivative of a one-bond Wilson kernel instead contributes
`tr(U_e^(-1)W_e)/2-1`. Subtracting the scalar above therefore
gives exactly

\[
\frac12\operatorname{tr}_{\mathbf2}(U_e^{-1}W_e)
-\frac{I_2}{I_1}.
\]

All other kinetic factors and the source are held fixed by this
local derivative. In particular this is not the common physical
beta derivative of the spatial potential or of the full marked
current. The result contains no additional `1/beta` shift.

## 3. Complete density derivatives in Haar integration by parts

For the score-first order, the right Haar derivative acts on
the right K kernel, and the full middle source stays between
it and the score kernel. For the Haar-first order, the Haar
generator acts on the *whole* product of the middle source
and right score kernel. Integrating this total derivative by
parts moves it to the left K kernel with one minus sign.

Thus the derivative of the canonical density is accounted for
inside the exact product rule. It is neither set to zero nor
commuted through the source. The same reasoning applies to
both original coherent source orders.

For the two-sided term, one integration by parts in the left
Haar color gives minus the product of the left differentiated
kernel, the complete source, and the right differentiated
kernel. The original two Haar color positions are kept in
their order; no left/right Lie-bracket sign is hidden in an
exchange of differentiations.

The integrations are on the full compact product Haar space
before physical restriction. They do not require individual
charged Haar generators to preserve the physical Hilbert space.
At fixed finite N and beta the Wilson kernels are smooth, and
the full finite Fock source is smooth on the original mass cap.
The composed kernel identities therefore have their usual
bounded smoothing extensions. No inverse T is applied to an
arbitrary vector.

## 4. Four derivative signs and both SU(2) product orders

I independently differentiated the two original Wilson trace
arguments. Left variation of W gives `T_j W` and
`-W^(-1)T_j`; right variation gives `W T_j` and
`-T_j W^(-1)`. These yield exactly the four traces in equation
(7), including their respective `+beta/2` and `-beta/2`
coefficients.

For an outgoing bond the long product is

\[
(V_eW_e^{-1})(W_eU_e^{-1})=V_eU_e^{-1}.
\]

For an incoming bond it is

\[
(U_b^{-1}W_b)(W_b^{-1}V_b)=U_b^{-1}V_b.
\]

The two neighboring factors occur in reversed relative order
between these two cases. The original Pauli multiplication
identity consequently gives the plus outgoing epsilon trace
and minus incoming epsilon trace of equation (9).

There are two independent minus signs in the two-sided kernel:
the Haar integration-by-parts sign and the derivative of the
right Wilson kernel. Their product is positive. The native
coefficient `2/beta^2` then leaves `+1/2` times the outgoing
epsilon contraction, and the native incoming minus sign
reverses that contraction. Each score pair, multiplied by
`-1/beta`, contributes `+1/2` times its two centered
scalar-times-trace terms. Combining these exact contributions
proves the coefficient in equation (8).

Only the long group products lose their W dependence. The
entire source, potential and both kernels remain inside the W
integral. The full Fock matrices at U, W and V are not
commuted with one another.

## 5. Independent check of the absorbed leading identity

The original electric anticommutator kernel has coefficient
`-1/2` times the four neighboring trace terms in equation (10).
The outgoing leading conjugation is `U_e` on the left and
`V_e^(-1)` on the right. Its trace changes sign on reversing
that SU(2) product. The original incoming leading conjugation
already has its explicit subtraction. Together these give
the `-1/2` times long-curvature coefficient in equation (11).

Subtracting that leading coefficient from `I_2/I_1` times the
electric-current coefficient gives precisely the `+1/2`
two-step-minus-neighbor expression in equation (8). This
checks the original scalar absorption against both marks,
not just against an isolated derivative identity.

## 6. Original thermal pairing and the remaining comparison

The whole remainder mark is inserted between exactly
`T^((t-2)/2)` and `T^((N-t-2)/2)` and paired with the
complete electric-plus-magnetic column. The denominator is
exactly `N^3 Z_N c_2(t)`. The common polar unitary preserves
this full pairing. No time shift, change of mark length,
discarded thermal image or even-period restriction occurs.

I examined whether the kernel formula supplies a direct
relative bound from the inherited positive-cut moments. It
does not yet do so: those moments act on the already formed
complete-current column. The scalar coefficient here is
inside the W integral of a different full source mark.
Pulling it through that integral or either transfer arc would
require a proved source comparison or transfer-conjugation
estimate. Boundedness of the coefficient is insufficient to
preserve signed cancellations and the actual current scale.

The isolated one-link score has zero constant average, but
its other factors here include a second full Wilson kernel,
the complete canonical odd source, endpoint matrices, the
second current and both arcs. No zero-average statement for
that complete insertion follows. Nor is it the complete
four-dimensional score-square-minus-Hessian insertion of the
other Haar manuscript.

The author states all these distinctions explicitly. I found
no closed native-remainder relative estimate, numerator sign,
mass residual construction or justified new leaf.

## 7. Checks actually replayed

Under Python isolated mode I loaded the final author checker
with `runpy.run_path` and invoked:

* `check_full_kernel_ibp`;
* `check_both_color_product_orders`;
* `check_scalar_centering_and_original_arcs`.

All three groups passed. Their frozen output is in
`native_kernel_review_replay.json`. It includes eight complete
ordered product-rule checks, both generic quaternion product
orders, all three colors, eighteen native-coefficient checks
on three noncommuting SU(2) triples, and the scalar/arc
normalization checks. These replays add zero new distinct
check groups.

The finite checks do not evaluate the interacting compact
integral or establish the missing uniform comparison. This
is an internal AI analytic review, with no external human or
formal proof-kernel certification claimed. The supported
score remains 40.44.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/connected_thermal`.
