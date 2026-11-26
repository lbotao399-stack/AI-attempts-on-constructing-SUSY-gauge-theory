# Complete physical Ward conditioning toward Wilson score 41

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI system: ChatGPT, GPT-6 Astra Pro; authors and distinct reviewing
agents are attributed in the linked files.
[Issue 104](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104),
task `stage41-ward-20261124`, under Issues 72 and 15.

Scientific input: `510b290145227725715cff8cd36b0842652beb48`, tree
`9d97f9168ab792f576f2e443339454315cbdbb07`.
**Accepted score: 40. Requested next score: 41. B08 remains open.**

This packet supplies quantitative components of the original physical
mass condition and its complete scalar/source input. Every original
field, Majorana source degree, coincident contact, saturated coefficient,
kernel normalizer and reference compensation is retained. The fixed
terminal comparison does not prove that the repeatedly integrated
physical density satisfies its hypotheses.

## 1. Complete mass marks

The [mass-mark theorem](mass_marks/complete_mass_mark_bounds.md) proves
all derivative orders for the original source minor. In the notation
of that theorem, the lattice has V sites, the insertion has 2k complete
source rows, and r is the mass derivative order. For every real m > -1,

\[
\left|\partial_m^r P_{m,F}(U)\right|
\le
\frac{(6V-k)!}{(6V-k-r)!}(m+8)^{6V-k-r}
\prod_{j=1}^{2k}\|F_j(U)\|_2,
\qquad 0\le r\le6V-k.
\]

Higher derivatives vanish exactly. The proof uses the full complementary
Pfaffian polynomial and its complex skew unitary congruence, including
all zero singular pairs. It never divides by a background Pfaffian.
The factorial is sharp in the stated norm-bounded matrix class.
The physical partition lower bound then gives explicit normalized
derivatives of every order, also at complete source saturation and with
arbitrary joint gauge coefficients. The first derivative replaces the
earlier Cauchy bound by the exact degree factor. The exponential
terminal-volume normalization cost remains explicit.

[Distinct review](mass_marks/independent_review.md) ·
[Exact replay](mass_marks/verify_complete_mass_marks.py) ·
[Certificate](mass_marks/complete_mass_marks_certificate.json).

## 2. From complete density and sources to the original Ward root

The [canonical comparison](sources/canonical_norm_ward_comparison.md)
bounds the value and first mass derivative of every complete source
coefficient after signed physical normalization. It includes the
sourceful density difference, mass-dependent contacts and compensation,
the nonzero-denominator condition, and the explicit conversion from a
rooted norm plus its vacuum part to a global coefficient budget. Its
constants depend on the fixed terminal volume. It does not identify an
ordinary compact coefficient supremum with a transfer-operator norm.

The [terminal root theorem](mass/terminal_ward_root_stability.md) turns
these comparisons into strict determinant, endpoint and slope tests
for all six original physical amplitudes. If M_amp bounds their values
and first derivatives and epsilon bounds their complete differences,
the determinant and numerator errors are bounded by
`4 M_amp epsilon`, their derivative errors by `8 M_amp epsilon`, and
the slope-polynomial error by
`(64 + 16 kappa_W) M_amp^3 epsilon`.
The theorem proves a unique simple root, its displacement, its complete
interaction Lipschitz bound, and its exact interface with the previously
proved backward mass graph. Every required domain and image-membership
condition is stated.

The reference Wilson root of PR81 and the depth-dependent complete
blocked operator `D_b` are different references. Their complete density
and original transported sources must be matched; an interaction small
relative to `D_b` is not automatically close to the PR81 source law.

[Source review](sources/independent_review.md) ·
[Mass review](mass/independent_review.md) ·
[Six-amplitude algebra replay](mass/verify_terminal_ward_algebra.py) ·
[Algebra certificate](mass/terminal_ward_algebra_certificate.json).

## 3. Exact separation of the two coupling limits

The [ordered-limit calculation](mass/ordered_limit_separation.md)
specifies the previously unnamed channel constant in PR81 and gives
finite sufficient hypotheses for its simultaneous band. With the exact
parameters and original amplitudes specified there, equation (16) is

\[
\frac{N^5}{g^2}|c_i|,
\frac{N^5}{g^2}|s_i|,
\frac{N^5}{g^2}|\tau_i|
\le
\frac{N^{-1/4}}{15910068081600(\log N)^2},
\]

and equation (18) is

\[
\left|\frac{N^9}{g^4}\delta\right|
\le
\frac{2N^{-3/2}}{15910068081600^2(\log N)^4}.
\]

The positive ordered limit therefore cannot provide a uniform
determinant margin on that band near the old bare mass. An explicit
necessary shifted mass window is also proved. These statements do not
exclude an additively shifted interacting root: they leave the ratio
of two small Ward quantities undetermined.

## 4. Complete stationary scalar action

The [scalar theorem](scalar/stationary_action_remainder.md) retains
the exact full Schur quadratic and proves both the cubic total-energy
estimate and an all-degree rooted Taylor-coefficient estimate for the
true stationary action. Substituting the physical fluctuation
`z = g_max Z` produces an explicit factor `g_max` after division by
the physical coupling square. The constants are uniform in volume and
initial canonical depth at fixed grouping and bounded width ratio.

Every inverse entry, winding contribution, intermediate coordinate,
terminal null direction and nonlinear degree stays in the fixed-chart
calculation. Cut comparison retains the deleted scalar value, the full
force square, the nonlinear displacement correction and the complete
Taylor remainder. The common-center Gaussian determinants are evaluated
at that same center.

The coefficient supports describe propagation in a fixed flat chart;
they do not assert local dependence on varying frozen reference
parameters. Identification with the next physical compact/source norm,
and identification of the exact quadratic with the prescribed next
reference, remain separate requirements.

[Distinct review](scalar/independent_review.md) ·
[Complete compact replay](scalar/verify_stationary_action.py) ·
[Certificate](scalar/stationary_action_certificate.json).

## 5. Criterion and continuation boundary

The [frontier audit](frontier_audit.md) inspects all eighteen remaining
one-point Wilson criteria, preserving their exact acceptance clauses.
B08 alone has all immediate prerequisites complete. The
[final criterion review](final_criterion_review.md) applies the unchanged
B08, C14, C15 and C18 conditions to this packet. None is completed by
these component theorems. The accepted totals stay 25 / 26 / 40.

The remaining constructive task is to prove that the actual repeated
physical output, with its exact original source dictionary, obeys the
terminal comparison margins and the backward graph bounds on the
prescribed simultaneous coupling trajectory. A verified reference root,
a positive physical normalizer and a small classical chart remainder
do not together establish that missing statement.

[CONTINUE.md](CONTINUE.md) records the exact continuation state for a
new conversation. [verification_manifest.json](verification_manifest.json)
records the executed checks, their limited scopes and file hashes.
The checkpoint preserves work; it does not assert unattended progress
after an active session ends.
