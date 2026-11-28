# Independent review of complete Wilson plaquette tilts

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/relative_tuning_45`. 28 November 2026 UTC. This is a distinct
internal AI mathematical review, not an external human review or a
formal proof-system certificate. It changes no canonical criterion,
assessment or score.

Scientific input: `015c166ec2a7d4a21ef26e006ceed4727db381cb`, tree
`565cc585c266bc62f23b5adbe92d8d154b983987`. **Accepted within its stated
mathematical scope.** The complete final author proof, verifier and
all seven imported sources were inspected; the author's eight check
groups and 613 exact assertions were independently replayed.

Frozen author-file SHA-256 digests:

| File | SHA-256 |
|---|---|
| `full_original_plaquette_control.md` | `4e9dc49f7635c5d16ee18b962af86f7d48cb7aaff4ed5e9fc47e7feb3680fcd6` |
| `verify_full_original_plaquette_control.py` | `e7d085e0fc1ec1e04210a9aa7fab566a4cb17d7c16962bc37ce3d78866e5dc6a` |
| `source_registry.json` | `8e6ce72286fda9d9e346b84981b70a5e74a2f55a589b274cad6c57d27733ad46` |
| `full_original_plaquette_certificate.json` | `7eb3b792457b0be0c699d8a94a4057070c4b113cf88ea59937cba4404697d08b` |

The arbitrary-period tilt/Hölder mechanism was supplied by coordinating
`/root` and developed by `/root/collective_control_45`. This reviewer
independently checked the noncommuting trace identities, signed-law
comparison and the positive single-plaquette marginal refinement.

## 1. Pinned complete physical inputs

All paths below are in the input tree. The inspected local bytes have
the displayed Git blob hashes.

| Input | Git blob |
|---|---|
| `n1/research/cliff40_20261126/15/b08_running_mass_20261128/global_source_control/sources/current_and_ward.md` | `05529a8a27a14f7d99d927dc5f1daac5a51e85f5` |
| `n1/research/cliff40_20261126/15/b08_defect/saturation/sources/all_slab_majorana_transfer.md` | `e43f6139774cd87ca54f764fa8f9705667c8726c` |
| `n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md` | `75324f1cb1179284b54652d2eb2dc8f16e2087a5` |
| `n1/research/cliff40_20261126/15/b08_theta_interface_control/scope/sources/wilson_mass_normalization.md` | `4ee9b8002ebc3b729d54cf3f2a25879079a0f901` |
| `n1/research/cliff40_20261126/15/b08_massive_endpoints_20261128/reference/inputs/compact_ward_root.md` | `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5` |
| `n1/research/cliff40_20261126/15/b08_running_mass_20261128/global_source_control/complete_source_block_improvement.md` | `660e2b2603ecc9be981fe0d4b638de71fb2d70b8` |
| `n1/research/cliff40_20261126/15/b08_running_mass_20261128/global_source_control/sources/conditional_energy_tails.md` | `098696d30c093d967eeabc293265476f771309bc` |

The transfer inputs prove the direct one-Majorana Fock congruence and
identify the full physical ordinary thermal trace and all source
marks. The mass-normalization input proves the signed-mass partition
lower bound. The compact-Ward input supplies the common event for all
sixteen spin structures, its separate absolute coordinate-minor
bounds, and the complete Chebyshev spin-structure comparison. The
final two inputs fix the raw-coordinate exterior norm, stereographic
cube, and the smooth-plaquette threshold. None is replaced by a
determinant square root with an unspecified sign.

The review found and corrected one provenance mismatch: the smooth
threshold is in `conditional_energy_tails.md`, not in the originally
listed `direct_negative_source_domain.md`. The final proof also
states explicitly that the inherited inverse norm `5184` applies at
the fixed mass `-1/2592`; its new thin negative window does not reach
that endpoint. The exact source bounds use the separate common-event
gap. These corrections are included in the frozen proof above.

## 2. All-antiperiodic transfers retain the whole Majorana field

Changing a spatial seam sign multiplies the corresponding covariant
shift by a real site sign. The complete shift remains real unitary.
Thus the original bounds

\[
B\ge(1-6\kappa)I,
\qquad
F_\kappa=E\det B\,\Gamma(2\kappa B^{-1})E^\dagger>0
\]

remain valid. All occupation degrees of the original `6N^3` complex
canonical modes remain in the exterior algebra; this still represents
one four-spinor adjoint Majorana field. The ordinary trace in a chosen
axis gives its antiperiodic spin sign. With all four signs antiperiodic,
any axis can therefore serve as the thermal direction. A proper frame
rotation and, when necessary, reversal of one axis preserve the full
Clifford action and the four spin signs. The gauge plaquette distance
is unchanged by reversal.

The canonical mass comparison likewise needs only real unitary spatial
shifts. In every such thermal direction it yields the exact bound

\[
Z_m\ge(1+m)^{6N^4}Z_{\rm gauge},\qquad m>-1.
\]

This includes the whole original mass cap and does not assume
pointwise positivity of the many-time Pfaffian at negative mass.

## 3. Exact four-axis dissemination at arbitrary period

Use the author's single-plaquette variable
`d_p=1-tr(U_p)/2`, so `0<=d_p<=2`. For `0<=lambda<=beta`,

\[
e^{-\beta d_p}e^{\lambda d_p}
=e^{-(\beta-\lambda)d_p}.
\]

There is no omitted constant for this shifted Wilson weight. If an
unshifted kernel `exp(beta tr(U)/2)` is used, the required additional
constant is `exp(+lambda)`.

Choose the first direction of the plaquette as time. The tilt changes
one bond convolution to the full Wilson convolution at
`beta-lambda>=0`. Its character coefficients are nonnegative,
including at zero coupling. Congruence with the full original slice
factor gives a positive trace-class modified one-step operator. The
single insertion is exactly a word with one such modified factor and
`N-1` original transfer factors. Schatten Hölder bounds it by the
`1/N` power of the trace with every time step modified, after division
by the original partition.

In the other direction of that plaquette, this entire first column is
a set of kinetic bonds in one time step. Their tensor product remains
positive. The same inequality produces the full two-dimensional
plaquette plane and a second factor `1/N` in the exponent.

For either transverse direction the current tilt is instead a positive
scalar multiplication `f` on a single spatial slice. Write `T` for the
complete original positive thermal transfer in that direction. The
one-slice trace is

\[
\operatorname{Tr}_{\rm physical}(fT^N)
=\operatorname{Tr}_{\rm physical}
 \bigl[(T^{1/2}fT^{1/2})T^{N-1}\bigr].
\]

Hölder applies to these two positive trace-class factors. Moreover,

\[
\operatorname{Tr}_{\rm physical}
 (T^{1/2}fT^{1/2})^N
=\operatorname{Tr}_{\rm physical}
 (f^{1/2}Tf^{1/2})^N.
\]

The latter is the exact partition with the tilt on every slice. These
are cyclic trace identities; they do not commute `T` and `f` or assume
operator monotonicity of their powers. Both scalar multiplications
preserve the physical space. Repeating in the fourth direction gives
the author's `1/N^4` partition-ratio bound. No restriction to dyadic,
even, or twelve-divisible periods is used. The construction applies
to every original period `3|N`, `N>=3`.

At `lambda=beta`, the modified convolution is positive semidefinite.
No step requires its inverse or strict positivity. Each auxiliary
partition is still an integral over the entire original compact link
and Majorana spaces.

## 4. Positive single-plaquette marginals and the signed-law distinction

In the all-antiperiodic theory choose a transverse thermal direction.
For every bounded nonnegative function of one plaquette,

\[
Z_m\langle f(U_p)\rangle
=\operatorname{Tr}_{\rm physical}(fT^N)
=\operatorname{Tr}_{\rm physical}(f^{1/2}T^Nf^{1/2})\ge0.
\]

The single-plaquette marginal is therefore a positive normalized
measure for every `m>-1`, even when the full joint gauge density has
negative Pfaffian regions. Apply this positivity to

\[
e^{\lambda d_p}
-e^{\lambda/(2\cdot311040^2)}
 \mathbf1_{\{\|I-U_p\|\ge1/311040\}}\ge0
\]

to obtain the one-plaquette exponential tail from the proven moment.
This use of positivity is confined to a single spatial-slice marginal.
It does not establish positivity for arbitrary events depending on
many times, and no signed joint union bound follows from it.

The earlier alternative using a full tilted signed integral split on
the common good event was also valid, but incurred an extra factor
`exp(2 lambda) eta`. The positive marginal removes that factor.

## 5. Action constants and complete partition normalization

For a fundamental SU(2) matrix,

\[
2(2-\operatorname{tr}U_p)=2\|I-U_p\|^2.
\]

Thus fundamental roughness at threshold `1/311040` has the displayed
cost `exp[-1/(48372940800g^2)]` at `lambda=beta=4/g^2`. If the roughness
were defined using the adjoint distance, that constant would change;
the author's theorem must keep the fundamental-distance convention.

With the author's stereographic coordinate radius `r=min(1,g/24)`,
the complete near-identity gauge cube has Haar measure at least
`[r^3/(2 pi^2)]^(4N^4)`. This radius is not the fundamental chord
distance of a link. The inherited simultaneous geodesic argument
has generator norm at most `2 sqrt(3)r` on each link and bounds the
action increment by `576` times the number of selected links times
`r^2`. For all `4N^4` links, the exact arithmetic is
`576 (4N^4)(g/24)^2=4N^4g^2`. All six plaquette planes remain in
that full second derivative. The roughness moment therefore has prefactor

\[
\left(\frac{m+8}{1+m}\right)^6
e^4\left(\frac{2\pi^2}{r^3}\right)^4.
\]

The exponents are `6` and `4`, because the complete Pfaffian degree is
`6N^4` and the dissemination power is `1/N^4`. In particular this
version does not retain the obsolete block-chessboard exponents
`96` and `64`.

## 6. Spin comparison and every coordinate source

The inherited common event applies to every spin sign and to each
complete coordinate-minor absolute law. On it `Re D_W(m)>b=m+u>0`,
the full Pfaffians have the positive original orientation, and their
ratios have the inherited bound `exp(+-E_N)`. Its complement has
absolute probability at most `eta` in each law of nonzero
normalization.

Comparing the two good vacuum integrals gives an upper bound
`exp(E_N)/(1-eta)` for the ratio of absolute normalizations. Thus a
single original absolute rough event costs at most
`exp(2E_N)/(1-eta)` times the all-antiperiodic signed marginal event
plus `eta`. Sum over the `6N^4` plaquettes only after returning to the
positive original absolute law. Restrict the union to the good event
first, and add its original complement once. The result has one final
`+eta`, not `6N^4` copies of that final term.

For a complete coordinate source with `2k` original generators,

\[
|P_{m,I}(U)|\le b^{-k}w_m(U)
\]

on the common event, by the norm of the full inverse and the full
complementary-Pfaffian identity. The independent absolute-minor
estimate bounds its complement by `eta/(1-eta)` times its good
integral. Finally `Z_m>=(1-2eta)Z_abs`. These three statements give
exactly the author's all-degree coefficientwise rough-source bound.
An identically zero coefficient has zero absolute contribution and
does not require normalization.

Every degree through complete saturation is retained. The bound is
coefficientwise for the full source family; it is not a claim that
summing exponentially many arbitrary source coefficients gives a
volume-uniform constant. The original current polynomial is handled
by summing its actual finite coefficients, with no deleted terms.

## 7. Running coupling and the remaining mass question

For `g_N^2=K_0/log N`, the main union bound contains

\[
N^{4-1/(48372940800K_0)}(\log N)^6.
\]

It tends to zero for `0<K_0<1/193491763200`. In the inherited domain
`-u/2<=m<=1/2592`, the Chebyshev spin-comparison error tends to zero,
while `eta` tends to zero faster than every fixed inverse power of
`N`. Fixed-degree source costs `b^(-k)` add logarithmic factors.

This is actual simultaneous rough-plaquette and absolute source
control. It supplies neither the sign of the two independent physical
current products nor a lower relative margin for their determinant.
The same inherited source already proves that a polynomially visible
odd channel must lie at

\[
m_N\le-u+C\frac{\log N}{N}.
\]

The new thin negative comparison window does not include that eventual
mass region. A stronger bound valid there, or another integrated
longitudinal estimate, is still needed for the intended critical mass.
No claim is made that the physical numerator signs, original
admissibility, or the tuned residual limit have now been proved.

## 8. Independent checks

`verify_tilt_independent.py` performs four declared groups. Its finite
hopping check uses the complete period-three torus with `972` original
Majorana coordinates, all four spinors and all three colors. Exact
integer sparse multiplication verifies the directional unitaries,
seam independence before the first winding, and the nonzero first
winding difference. The other groups check the full noncommutative
trace words, shifted/unshifted scalar convention, original SU(2)
action normalization, complete-volume exponents, signed-error
algebra and the weighted sum over all exterior degrees, including the
entire `2^972`-slot coordinate source family by its exact binomial
identity. They are independent finite algebra checks, not evaluation
of a full compact physical integral. The written transfer and
comparison arguments supply arbitrary-period statements.

No `N=36` physical integral was evaluated. No extra credit is claimed
by this review.

The independent author replay is retained in
`independent_author_replay.json`. Its eight replayed groups are not
counted again as new checks. The independently written verifier's
four groups are retained in `independent_exact_certificate.json`.
