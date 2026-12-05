# Independent scientific review for integration of the positive endpoint

Date: 2 December 2026, America/Los_Angeles.
Human operator: Li Botao. Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/endpoint_review`, a distinct review agent. This reviewer did not
author the endpoint theorem, its executable, its original acceptance
review, or the proposed integration. This is an internal AI review,
not external human refereeing or proof-assistant verification.

## Decision and exact scope

**ACCEPT the existing Wilson–Majorana B08.3.4 theorem for integration,
with its existing one-sided scope and unchanged weight 1/25.**

The reviewed science is pinned to
`9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`; the accepted ledger and exact
B08.3.4 text were read at
`62730ff0206b84aa915a358827b7b88c0dc86755`. The live PR #262 remains
unmerged at review time. Live Issue #149 is open and assigned to
`lbotao399-stack`; this review changes neither ownership nor issue state.
The current main instructions and November construction priority were
read before the review.

This acceptance is scientific input to an integration review. It does
not independently approve the integration diff, every historical
scoring revision, or every other claim on the parent science branch.
Those checks require their own evidence. Applying an already accepted
score to main must be reported as integration of prior results: this
review supplies **zero newly proved construction credit**.

## Statement independently checked

For the original theta-zero, unfluxed Wilson gauge law with one adjoint
Majorana field, periodic spatial and antiperiodic temporal conditions,
the same complete source definitions, and

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
g_N^2=1/\log N,\qquad\beta_N=4\log N,
\]

the theorem constructs the explicit integer

\[
m_N^+=1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3}.
\]

It proves strictly positive raw and normalized complete original
numerator and Ward determinant at that mass. The leading coefficients
and their lower bounds are inherited, explicitly attributed inputs;
the additional coefficient estimate controls every lower mass power.
Neither product in

\[
P_N=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta_N=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1
\]

is replaced by a same-history expectation. Each factor is its complete
independently integrated original amplitude.

## Analytic audit

### Original operator, source rows, and normalization

I checked the source conventions against the original `current_and_ward.md`
and `original_condition.md` copied at the immutable science revision.
For a unitary color/spatial shift commuting with its directional Clifford
matrix, the full paired Wilson hop is unitary because the two Clifford
projections are orthogonal. This includes the antiperiodic temporal shift.
Consequently, on the auxiliary circle `|m|=16`, the stated bounds are

\[
\|D_W(0)\|\le8,\qquad
\|D_W(m)\|\le24,\qquad
\|D_W(m)^{-1}\|\le1/8.
\]

The inverse appears only on this invertible complex circle. The physical
source amplitudes remain entire complementary Pfaffian polynomials;
physical singular backgrounds are retained. The absolute Pfaffian bound
`24^(6*N^4)` follows from the finite skew matrix identity and its operator
norm, without replacing the oriented physical Pfaffian by a determinant
square root in the measure.

The original eight signed unitary clover terms, each of absolute weight
`1/8`, give `||F_mu_nu||<=1`. With the original generators
`-i sigma_a/2`, the sum of squared color coefficients is at most four.
The complete six-plane Clifford Hilbert–Schmidt Gram is `4 I_6`.
The squared complete local source-row norms are therefore at most 96
for `chi` and `S_0`, and 48 for `T_0`. No output spinor or color is removed.

The point-probe to two-sheet replacement is justified only **after
complete integration**, by spatial translation invariance. The proof
uses it in precisely that order. Disjoint site columns then give the
sheet norms and the cancellation

\[
\frac{96N^3}{N^3}\frac18\,24^{6N^4}
=12\cdot24^{6N^4}.
\]

The readout matrices are unitary, so Hilbert–Schmidt Cauchy introduces
no additional spinor factor. The centered temporal difference has
absolute weight `1/2+1/2=1`; spatial divergences cancel in the periodic
sheet sum. Normalized Haar measure and the original Wilson weight at
most one preserve the bound after complete integration. This proves
the stated separate circle bound

\[
|P_N(m)|,\ |\widehat\delta_N(m)|
\le288\cdot24^{12N^4}.
\]

### Inherited leading coefficients and all lower coefficients

I read the full leading-coefficient calibration and determinant-anchor
proof, including its complete transfer spaces, electric-reflection sign,
source test functions, finite inverse moment, and Jensen propagation.
The exact Clifford traces yield the original coefficients
`-2 B(t-1) E(t-1)` and `-4 B(t) E(t-1)`. The signs `B>0`, `E<0` and
their quantitative floors are proved in the cited pure-gauge coefficient
integrals. Those coefficient integrals are not substituted for the
physical finite-mass measure. Their beta domains include every
`beta_N=4 log N` for the declared cutoffs.

The resulting common lower bound for the two leading coefficients is

\[
\frac{288}{N^{192N^4}(416\log N)^{4N/3}}.
\]

Cauchy's formula on the complete raw polynomials gives the coefficient
bound `288*24^(12*N^4)/16^k` for every mass degree `k`. The full lower
coefficient sum is strictly less than

\[
288\cdot24^{12N^4}\frac{16}{15}
=\frac{1536}{5}\,24^{12N^4}
<512\cdot24^{12N^4}.
\]

This estimate is applied to each polynomial separately. Multiplication
of the common leading floor by the constructed `m_N^+-1` gives

\[
576\cdot24^{12N^4}
\left(\frac N{\log N}\right)^{4N/3}
>512\cdot24^{12N^4}.
\]

Every lower power at `m>=m_N^+>1` is bounded by the next-to-leading
power. Subtracting all lower coefficient moduli leaves the precise
strict margins in the theorem. This is an analytic argument for all
declared cutoffs, independent of any finite list of test periods.

### Signed partition and the paired interval

I checked the signed partition floor and its original mass-comparison
input. The complete positive thermal transfer comparison retains all
Fock occupations and uses min–max eigenvalue comparison before summing
transfer powers; it does not assume operator monotonicity of those powers.
The large-mass coefficient is the original pure-gauge partition, with
its normalization retained. It gives the stated positive partition for
every `m>-1`, including the entire declared interval
`[-1/2592,m_N^+]`.

The original normalized amplitudes are therefore continuous on that
interval. At positive mass, `Z_N<=(m+8)^(6*N^4)` supplies the theorem's
normalized strict margins. No pointwise Pfaffian positivity is assumed.
Interior zeros of the Ward determinant are not excluded by this argument.

## Acceptance boundary that must survive integration

The frozen B08.3.4 statement requires the declared positive side on
the same family and paired interval as B08.3.3. It does not require the
negative sign to have been proved first. The manifest fixes both sides,
one constant `K0=1`, and every three-divisible `N>=36`. There is no
separately prescribed physical output coupling in this particular
supplier. The proof cannot discharge such a constraint if one is later
added to the intended common trajectory.

The upper mass is an auxiliary heavy endpoint, well outside the original
critical cap. The frozen sign statement permits this wider auxiliary
search interval only while B08.3.5 retains the original critical/residual
condition inside `[-1/2592,1/2592]`. I checked that the proof, manifest,
accepted ledger, and scope audit explicitly preserve this restriction.
The theorem does not localize a zero in the cap and must never be described
as having done so. Cap-only conditioning or current estimates are not
extended to the heavy endpoint by this review.

Thus B08.3.3, B08.3.5, B08.4, B08.5, aggregate B08.3 and B08 remain
incomplete. No C14–C18, continuum, renormalized Ward, supercharge,
vacuum, or general-theta conclusion follows. The later v2 campaign
rubric is separate from this unchanged map-1.5 assessment.

## Exact local replay and source binding

I fetched 15 files directly at the immutable science revision and checked
their complete local bytes against the returned Git blob IDs. The final
source manifest records **15 matches, zero mismatches**. This includes
the three main inherited proof notes, their original mass-normalization
input, the original current and Ward condition, the endpoint proof,
construction manifest, checker and frozen receipt. Formatting of two
downloaded notes initially lost trailing blank lines; the exact original
bytes were restored before the final hash check. No scientific text or
checker was edited.

Executed from the isolated fetched snapshot:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/mass/verify_explicit_positive_endpoint.py
```

Environment: Python 3.12.16, SymPy 1.14.0. Exit code: zero. Standard
error: zero bytes. The two primary exact groups pass. Standard output
is byte-identical to the frozen receipt and has SHA-256
`e85ef9c3408d1004110f17394c07bc1c2ccc294a19162481b2078ae1e7b76c00`.
The replay retains the entire 192-position fixture, all four spinor
outputs, three colors, 96 complete clovers, four paired hops and the
antiperiodic seam; it also checks the exact coefficient budget and
first-cutoff prime exponents. These checks support the analytic proof.
They do not evaluate the interacting gauge integral or certify analytic
uniformity by themselves. Repeated execution is not additional evidence
groups or additional credit.

The existing award remains exactly

\[
\frac{1011}{25}+\frac1{25}=\frac{1012}{25}=40.48.
\]

It was already proved and reviewed before this integration. The current
task may publish this fresh review as additional assurance, while
preserving the original authorship and zero newly proved increment.
