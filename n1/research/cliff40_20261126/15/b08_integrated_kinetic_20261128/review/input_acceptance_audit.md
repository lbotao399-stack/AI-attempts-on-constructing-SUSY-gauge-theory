# Original Wilson acceptance and final scope audit for the 40.35 continuation

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/scope_review`.
Task `cliff40-15`, Issue 149, PR 166. Declared input:
`c8445b5a2f305f4a6599b312748db00fc878ce47`.

This is an internal AI scope audit. It is not external human refereeing or
formal proof verification. The coordinator read the live Issue and current
main instructions. This reviewer read the local published input, the full
relevant acceptance, the obstruction register and earlier proof attempts.
The five acceptance files independently match their Git blob hashes in
the complete live input tree fetched by the coordinator (2048 blobs, no
truncation). Exact local and remote hashes and the recursive acceptance
extraction are in `input_acceptance_audit.json`. This reviewer did not
separately fetch the tree.

**Scope decision: retain map 1.3.0 and the accepted Wilson score 40.32.**
The reviewed continuation proves new bounds on the original functional,
but none supplies the remaining actual tuning-domain conjunction. This
receipt approves neither a new completed gate nor a numerical refinement.

## 1. Exact existing acceptance

The declared input contains 75 original milestone identifiers, 81 atomic
gates, and total weight 100. Exact rational summation gives

\[
40+\frac15+\frac1{10}+\frac1{50}=\frac{1008}{25}=40.32.
\]

There are 42 incomplete Wilson atomic gates. The smallest is
`B08.2.2.2`, of weight `4/50`. Thus the next score supplied by completing
this existing gate would be

\[
\frac{1008}{25}+\frac4{50}=\frac{202}{5}=40.40.
\]

No existing incomplete gate has weight `3/100`. A request to reach 40.35
does not establish or select a new mathematical acceptance statement.

| Gate | Weight | Entire remaining requirement |
|---|---:|---|
| B08.2.2.2 | 4/50 | Original determinant and complete physical response estimates apply on the actual tuning/trajectory domains, with sufficient cutoff dependence after every independent gauge integral |
| B08.3 | 1/5 | Actual masses or sufficient original physical Ward residuals at every required regulator on the specified simultaneous coupling data |
| B08.4 | 1/5 | One compatible interacting bare trajectory, including additive tuning and the same physical zero-mass limit |
| B08.5 | 1/5 | Actual critical locality and complete source control, with identification of the soft mass in the complete renormalized local output |

The original controlled-residual option remains

\[
N\left|\frac{P(m_N,4\log N/K_0)}
{\widehat\delta(m_N,4\log N/K_0)}\right|\longrightarrow0.
\]

Exact roots, a physical mass gap, a particular endpoint-bracketing method,
an arbitrary larger mass strip and complete ultraviolet closure are not
extra B08 acceptance requirements. The actual hypotheses used for the
same physical sequence still need proofs.

## 2. What is already supplied

The input proves a nonempty regular mass interval and an explicit absolute
calibration on one simultaneous running family. These intervals are
selected by the denominator. Their existence does not place a physically
tuned mass inside them or bound the required physical residual there.

The exact original numerator has even degree `12N^4-2N/3` and a positive
highest coefficient. The determinant degree is one less. These facts
do not force a real numerator zero away from determinant zeros. The
earlier full algebraic counterexample to that inference is preserved.

The original finite thermal transfer bounds control specified normalized
bare source coefficients. They do not supply the gauge-absolute full
source norm or the complete hierarchical source bounds after physical
rescaling on a tuned negative-mass domain. Repeating the existing
partition-cancelling Schatten estimate would not close a new gate.

For the complete kinetic comparison, nonnegative polynomial coefficients
give an exact ratio of even-plus-odd sums to even-minus-odd sums. The
needed quantitative balance is still an assertion about the original
gauge integral. The kinetic trace and degree bounds alone do not provide
it. The physical clover current also need not annihilate a Wilson kernel.

## 3. Results accepted at their stated mathematical scope

| Result | New statement | Separate analytic review and boundary |
|---|---|---|
| Original Wilson crossing | A constant compact-link family has the complete special-block Pfaffian `m^2(m+2k)^2(m+2)^2`. All other Fourier blocks are controlled. At every fixed negative mass in the stated interval, the full kinetic-comparison ratio has infinite Haar essential supremum on positive-vacuum neighborhoods. | [Normalization review](normalization_analytic_review.md). This rules out a uniform pointwise method; it does not rule out a gauge-integrated estimate. |
| Integrated kinetic comparison | The bad-event estimate for every original coordinate minor controls the full finite-rank correction after the original signed gauge integral. The normalized error contains `eta/(1-2eta)` and terminates at the correction half-rank. | [Base theorem review](../normalization/reviews/integrated_kinetic_analytic_review.md), by `/root/normalization`. Complete finite sources and the finite complex-theta disk are included at their explicit conditions. |
| Adjustable threshold and wider interval | The original all-minor proof permits every positive `u<=g^2/146279772979200` with its box admission retained. The interval `-1/[1000N(log N)^(1/4)]<=m<=0` gives normalized vacuum error at most `2N^3462 exp[-N^2 sqrt(log N)/8]`. | [Adaptive interval review](adaptive_analytic_review.md). Complete source error and its good-event contribution are retained. The interval has no proved tuned-mass inclusion. |
| Complete physical currents | The all-field clover Gram estimate leaves only four potentially large relative eigenvalues. The full norm therefore needs only the first two local inverse moments, independently of the number of current outputs; the integrated formula includes mass zero. | [Current review](current_analytic_review.md). All additional raw sources are retained with their stated larger moment requirement. The negative-mass comparison still carries its explicit partition loss. |

All these results retain the original gauge and Majorana integrations,
the full spinor outputs, the original physical partition, and the complete
finite source polynomial at background kernels. The eigenvalue counting,
coordinate-minor expansions and auxiliary finite algebra checks do not
replace the physical field space. The source-charge compatibility
conditions and the inherited physical source rescalings are retained.

The three primary component verifiers declare respectively 17, 41 and 37
grouped exact checks, totalling 95. This reviewer independently executed
the first two components, giving 58 successful grouped checks; the third
component was separately replayed successfully by `/root/normalization`
and `/root`. The
source-subset fixture counts are not added again to the primary count.
Finite exact fixtures verify their declared algebra and constants;
the arbitrary-field and arbitrary-cutoff statements rest on the written
analytic proofs and their stated suppliers.

## 4. Direct source extension and review independence

After the preceding proofs were frozen, this reviewer proposed applying
the same absolute-minor law directly to every original source coefficient.
The resulting explicit interval is

\[
-\frac{g^2}{2\cdot146279772979200}\le m\le0.
\]

The [formal proof](../normalization/direct_negative_source_domain.md)
was written by `/root/normalization` and accepted at its stated scope in
the [distinct analytic review](direct_source_analytic_review.md) by
`/root`. The repaired final proof has SHA256
`f01a99953f690e691797e92f1faf1e2df7e7d4cca58859a94cdff0c0867b6b63`.
Its exact proof, review and replay receipt hashes are recorded in the
adjacent structured audit. I checked these frozen hashes and read that
review. I am an idea contributor to the extension and give it no
independent mathematical acceptance in this receipt.

The scope conclusion remains unchanged after its separate acceptance.
The complete original-source estimate does not prove the physical Ward
determinant margin, the mass condition, or actual tuning-domain inclusion.
It does not bound the kinetic comparison on this larger interval merely
by bounding the original source coefficients.

## 5. Exact remaining physical requirement

The inherited visibility result requires a polynomially visible separated
channel on the logarithmic running family to obey

\[
m_N\le-\frac{K_0}{146279772979200\log N}
       +C\frac{\log N}{N},
\]

where the fixed positive `K_0` is the prescribed running-coupling constant
and `C` is the finite constant in that inherited visibility estimate.
The adaptive interval has width divided by `g_N^2` exactly

\[
\frac{(\log N)^{3/4}}{1000K_0N}\longrightarrow0.
\]

Even the larger direct-source interval has only half the leading
negative displacement required by the displayed visibility inequality:

\[
\frac{K_0}{2\cdot146279772979200\log N}
       -C\frac{\log N}{N}>0
\]

for all sufficiently large required periods. Thus these intervals do not
provide a polynomially visible critical family merely by expanding the
domain on which normalization or full source bounds hold. No claim that
an actual critical mass lies inside them is made.

Consequently `B08.2.2.2` remains partial: its actual-domain determinant and
response conjunction is missing. `B08.3` remains partial because no
actual physical mass or sufficient residual is constructed. `B08.4`
remains open because the same interacting trajectory is not supplied.
`B08.5` remains partial because the full critical output and soft-mass
identification are not established. The original complete atoms
`B08.1`, `B08.2.1` and `B08.2.2.1` are unchanged. No full `C14`,
continuum hierarchy, or current-identity gate is completed by these
finite-domain estimates.

I also re-read the entire unchanged `C14` and `E07` records, independently
of the B08 decision. The Wilson remaining condition for `C14` is exactly:

> Prove the physical normalized source and composite estimates on a mass
> domain containing the interacting critical trajectory; control any
> absolute-to-signed partition ratio or replace that comparison by a valid
> same-measure mechanism.

The two-moment current theorem retains its `N^5` spectral factor, local
density factor and original physical source rescalings. It supplies
finite-cutoff integrability at nonnegative mass and retains its explicit
loss at negative mass. The direct-source extension supplies the stronger
bounded-row estimates on its stated negative interval; that interval has
no proved critical inclusion, and its bounded-row budget does not cover
every physically growing composite or the required conditional output
norm. Preserving all kernels and using only two moments meet useful parts
of the criterion but do not prove this remaining conjunction. `C14`
therefore remains partial.

`E07` requires the physically normalized complete regulator-defect sum to
tend to zero or to have the required signed cancellation. Its unchanged
clauses retain the reconstruction variation, gauge-action derivatives,
and differentiated fermion minors and backreaction; an alternative
regulator must enumerate and control all its actual corresponding defects.
Neither new source theorem provides that complete defect estimate or its
vanishing rate after the original growing supports and physical
rescalings. A full current insertion norm alone establishes neither its
divergence identity nor the response of the action and measure. `E07`
therefore remains open on the Wilson route.

## 6. Credit and publication boundary

The map remains 1.3.0: 75 original milestones, 81 atomic gates, total
weight 100; native scores 25 and 26; Wilson score `1008/25=40.32`.
No acceptance text, gate weight or status is changed by this receipt.
A mathematically motivated map revision remains permitted by the existing
workflow, but none is proposed or approved here. The requested score
40.35 is not attained by the reviewed evidence.

The general-theta family remains unassessed. Its interface estimates do
not themselves add historical theta-zero credit. This receipt reviews
the local science and its acceptance scope; it certifies no subsequent
commit, remote publication or acceptance-tool execution. Neither a finite
check, a coordination validator nor an internal AI review is a formal
verification of the full construction.
