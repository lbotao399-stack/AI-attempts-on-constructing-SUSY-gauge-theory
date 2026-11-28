# Complete electric placement and canonical transfer inequalities

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
ChatGPT, GPT-6 Astra Pro, with the authors and distinct internal AI
reviewers identified below. Task `cliff40-15`, Issue 149, PR 166.
Input commit: `5adae318448dc7b80b2eb4d7273e38c138725f3f`.

## Results and their exact scope

The original Wilson--Majorana current, canonical normalization,
all coherent orders, and the full physical thermal trace are retained.
The new results concern the next differentiated-source comparison.
They do not establish the original physical numerator signs or an
admissible mass sequence at `g_N^2=1/log N`.

1. [Exact kinetic placement](exact_kinetic_placement.md), by `/root`,
   places the entire original electric identity on
   `T=K^(1/2) v F_m^can K^(1/2)`. Every mark retains both outer
   `T^(1/2)` factors. The leading link conjugations become the paired
   `K^(-1/2) U K^(1/2)` and its adjoint, around the entire density
   source. This complete-factor route avoids differentiating the polar
   unitary; it does not set that derivative to zero. The intervening
   one-gluino columns still require their own comparison with the
   actual complete-current denominator.
2. [Symmetric electric density remainder](electric/symmetric_electric_density_remainder.md),
   by `/root/electric_estimate`, combines the standalone density
   derivative and the full epsilon term into exact Haar
   anticommutators. It proves the complete first-derivative form bound
   with coefficients `48 sqrt(2) N^(3/2)/beta` and `6336 N^3/beta`.
   At `beta=4 log N`, these coefficients are
   `12 sqrt(2) N^(3/2)/log N` and `1584 N^3/log N`.
   The bound alone therefore supplies no vanishing physical relative
   error on the requested family.
3. [Complete point-split Fierz calculation](electric/complete_point_split_fierz.md),
   by `/root/electric_estimate`, proves the full coincident cancellation
   and rewrites the original cubic as covariant fermion differences.
   The actual point-split cubic remains nonzero. At identity links its
   complete coefficient-square sum, including the original `g^2/4`
   factor and all four output spinors, is exactly `120 g^4`.
   This coefficient norm is not a physical thermal norm. The example
   excludes only finite pointwise multiplication factorization through
   the original clover current; integrated Ward identities and their
   complete contacts still require analysis.
4. [Complete canonical density cone](physical/direct_sign_route_exploration.md),
   by `/root/temporal_mass`, proves the positive-mass full canonical
   matrix inequalities, its complete spectral exclusion interval, and
   the two full-block logarithmic bounds. Ordered products retain the
   required adjoints. The canonical annihilator/creator grading is
   distinct from the output-spinor `gamma_0` in the physical numerator.
5. [Canonical-row inequality for the original transfer](physical/full_transfer_canonical_row_inequality.md),
   by `/root/temporal_mass`, proves a linear positive-mass inequality
   that survives the complete gauge convolution. It retains every
   canonical row and charged intermediate column. The arbitrary
   multiplication-row identity has its exact canonical anticommutation
   contact, its creator partner, and all six kinetic corrections.
   A complete 128-state auxiliary example gives the negative quadratic
   form `-20735*2593^5/(27*2592^6)` when those corrections are dropped.
   It tests that unrestricted extension, not the Wilson gauge integral.
6. [Polar commutator supplement](review/independent_polar_commutator_derivation.md),
   by `/root/acceptance_audit`, gives the exact Sylvester equation for
   the polar connection, its full thermally smoothed differentiability,
   and the stated source-free weighted estimate. It supplies no bound
   at an arbitrary current-weighted denominator. Its frozen header's
   timezone correction is recorded in
   [the metadata correction](review/polar_header_date_correction.json).
7. [Weighted transport and the actual magnetic coefficient](electric/weighted_canonical_row_transport.md),
   by `/root/electric_estimate`, gives the exact density-weighted forms
   of all six kinetic corrections. For the quadratic coefficient of
   the original magnetic annihilation family, the complete physical
   loop-character matrix element is exactly `1/2`. The resulting
   squared half-transport is unbounded while the first kinetic
   logarithmic expectation is at most one. The test keeps every clover corner and
   all original modes. It does not concern the actual thermal-current
   state and does not exclude cancellation in the full Majorana
   family, six-term correction, or electric/magnetic Ward readout.

## Distinct mathematical review

All reviews here are attributed internal AI reviews. They are neither
external human refereeing nor formal proof-system certification.
Shared mathematical suggestions and corrections are disclosed in the
respective reviews.

| Result | Distinct reviewer | Review |
|---|---|---|
| Complete kinetic placement | `/root/acceptance_audit` | [Review](review/distinct_kinetic_placement_review.md) |
| Symmetric density form | `/root/acceptance_audit` | [Review](review/distinct_density_form_review.md) |
| Full point-split Fierz calculation | `/root` | [Review](review/complete_point_split_fierz_review.md) |
| Complete canonical density cone | `/root` | [Review](review/canonical_density_cone_review.md) |
| Full transfer canonical-row inequality | `/root` | [Review](review/full_transfer_canonical_row_review.md) |
| Polar commutator supplement | `/root/temporal_mass` | [Review](physical/distinct_polar_derivation_review.md) |
| Weighted transport and actual magnetic coefficient | `/root/temporal_mass` | [Review](physical/distinct_weighted_canonical_row_review.md) |

## Original acceptance and remaining calculation

The input canonical assessment is

\[
\frac{1011}{25}=40.44.
\]

The separate [scope review](review/original_criterion_audit.md) applies the
unchanged map 1.5.0 criteria. The already credited complete-current
normalization supplier is not counted again. This packet neither
subdivides the remaining sign/existence leaves nor changes their
weights or quantifiers.

For this comparison route, the next calculation must control the entire symmetric density source,
all four centered kinetic-score orders, and their actual thermal
placements relative to

\[
N^3 Z_N c_2(t)
=\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2.
\]

The electric/magnetic mixed readouts, the original centered temporal
difference, the common prescribed coupling family, the fixed mass cap,
and the admissibility requirement must then remain in the original
Ward mass calculation. The desired conclusion is still unproved:

\[
g_N^2=\frac1{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N,g_N)\longrightarrow0.
\]

## Verification

The exact commands, primary-group counts, distinct replays, source
hashes, and frozen artifact hashes are recorded in
[verification_manifest.json](verification_manifest.json).
Primary scientific checks, reviewer controls, source-provenance
checks, and repository bookkeeping tests are reported separately.
The primary programs give

\[
3+4+3+2=12\quad\text{primary scientific check groups},
\]

\[
97+149+146+51=443\quad\text{exact assertions}.
\]

The polar supplement's 50 algebra assertions and the root review's
eight separate neighbor-sign controls are auxiliary verification;
they add no primary groups. Replaying an author's program does not
increase the count.
Initial failures and their corrections remain in this packet.
The full interacting `N=36` integral was not executed.

The ledger, criteria, weights, canonical assessment and coordination
assessment are preserved. This research publication itself adds no
completion credit.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`, for the named authors
and separately attributed internal AI reviews.
