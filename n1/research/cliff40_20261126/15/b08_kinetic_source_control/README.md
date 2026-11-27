# Original Wilson kinetic and theta-source continuation

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro. Component authors and distinct
internal AI reviewers are identified below and in their signed reports.

**Requested target: 40.33. Accepted score: 1008/25 = 40.32.**
This packet proves three bounded results. It does not complete another
original atomic gate, so it adds zero construction points. The actual
negative-mass normalization, physical Ward tuning and compatible
interacting trajectory remain unproved.

Input PR 166: `3c2b94788222790c91d29f72d5ddf5cd53e147ea`.
Issue 149 / task `cliff40-15`; original Wilson B08 and C14 interfaces.
The previous [numerator and source packet](../b08_numerator_conditioning/README.md)
and every earlier proof remain unchanged.

## 1. A smaller complete source majorant at negative mass

The existing `K=Re D_W(0)` is the complete covariant Hermitian kinetic
matrix. Its Hermitian absolute-value function acts on the entire field
space. The new theorem proves, for every gauge configuration, every real
mass and every nonnegative source probe `t`,

\[
\begin{aligned}
\|P_m(U)\|_t
&\le\frac{\operatorname{Pf}\!\left(
C[D_W(m)+|K+m|-(K+m)+tF^\dagger F]\right)}{\operatorname{Pf}C}\\
&\le\frac{\operatorname{Pf}\!\left(
C[D_W(|m|)+tF^\dagger F]\right)}{\operatorname{Pf}C}.
\end{aligned}
\]

Both complete kinetic blocks, all off-diagonal terms, the actual hierarchical
source rows, all source degrees and kernel saturation remain. The new middle
term is pointwise no larger than the previous mass-reflection majorant.
Its correction is zero whenever the original Hermitian part is nonnegative.

[Complete proof](signed_source/full_kinetic_comparison.md).
The full twelve-generator finite fixture contains every one of its 4096
source subsets. A separate exact singular fixture has new probe
`365/2592^2`, strictly below the previous `391/2592^2`, while its vacuum
coefficient is zero and its saturated coefficient is nonzero.

The theorem still leaves a positive comparison integral divided by the
original signed physical partition. It does not prove that this ratio is
uniform on an actual critical-mass family.

## 2. Exact volume and mass cost of the kinetic correction

The original four spinors and three adjoint colors give the full trace
bound, for every negative mass and every compact gauge field,

\[
\operatorname{Tr}\bigl(
|\operatorname{Re}D_W(m)|-\operatorname{Re}D_W(m)\bigr)
\le8e^2|m|\left(1+N\sqrt{\frac{\pi|m|}{24}}\right)^4.
\]

The proof retains all closed covariant walks, including their original
thermal signs, before bounding them by a scalar periodic heat trace.
For the explicitly specified sequence `m_N=-c/log N`, with fixed `c>0`,

\[
\limsup_{N\to\infty}\sup_U\frac{(\log N)^3}{N^4}
\operatorname{Tr}\bigl(
|\operatorname{Re}D_W(-c/\log N)|
-\operatorname{Re}D_W(-c/\log N)\bigr)
\le\frac{e^2\pi^2c^3}{72}.
\]

[Full calculation and constants](kinetic_budget/full_kinetic_reflection_budget.md).
This is a trace budget for an auxiliary matrix comparison. The proof gives
an exact near-kernel example explaining why it cannot alone bound a
relative Pfaffian or physical partition ratio.

## 3. Exact linear theta-Ward cancellation, with its source scope

After the complete original gauge integration, every degree-one theta-Ward
coefficient of a raw hierarchical adjoint block source vanishes exactly
against a pointwise gauge-invariant scalar spectator. This follows from
gauge covariance of the full interface distribution and the exact identity

\[
I_3+\operatorname{Ad}(i\sigma_1)+\operatorname{Ad}(i\sigma_2)
+\operatorname{Ad}(i\sigma_3)=0,
\]

with the full spinor identity retained. No linear coefficient is deleted;
each is evaluated as zero. Fermion parity also makes every even source
coefficient zero.

The first remaining source degree is three. With the original physical
conversion `xi_cell=a^(-1/2)xi_phys`, its spacing factor is
`a^(|I|/2)a^(-1/2)=a^((|I|-1)/2)`. The complete raw-source theta Ward norm
therefore vanishes at fixed physical test spinor on the previous domain

\[
-\frac1{12N^4}\le m\le\frac1{2592},\qquad
|\theta|\le\frac1{16N^4},\qquad g_N^2=K_0/\log N,
\]

for the declared fixed finite physical source family and admitted periods.
The exact prefactor in the coefficient bound is `77414400/427`.

[Complete proof and summed bound](linear_ward/gauge_covariant_linear_theta_ward.md).
This cancellation does not apply to a gauge-singlet clover-dressed gluino
source, to an arbitrary gauge spectator, to an absolute integrand norm,
or to a measure at fixed retained coarse gauge field. Those distinctions
leave the required full local physical Ward conclusion open. A theta
interface result also earns no historical theta-zero credit.

## 4. Verification and acceptance

The three author programs passed **146 declared exact grouped checks**:
37 for the gauge-covariant theta cancellation, 70 for the full kinetic
source comparison, and 39 for its heat-trace budget. The counts of source
subsets inside a fixture are not added to those totals.

Run from this packet directory:

```sh
python3 -I -B linear_ward/verify_gauge_covariant_linear_theta_ward.py
python3 -I -B signed_source/verify_full_kinetic_comparison.py
python3 -I -B kinetic_budget/verify_full_kinetic_reflection_budget.py
```

These are exact finite algebra checks. Arbitrary-volume claims are the
separate analytic arguments in the proofs. No Lean theorem, external
human refereeing or complete continuum construction is asserted.

| Contribution | Author | Distinct analytic reviewer |
|---|---|---|
| Linear theta Ward cancellation | `/root/linear_ward` | `/root/acceptance_research` |
| Complete kinetic source comparison | `/root/signed_source` | `/root/linear_ward` |
| Full heat-trace budget | `/root` | `/root/acceptance_research` |

The [input acceptance audit](scope/input_acceptance_audit.md) preserves the
original gates. Final analytic reviews, actual replay outputs and frozen
hashes are linked by `verification_manifest.json`. The complete source
normalization, applicability to actual tuned masses, controlled physical
Ward residual, compatible trajectory and renormalized local-output
identification still require their original proofs.
