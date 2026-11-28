# Exact conditioning scope and the original Ward determinant

28 November 2026 UTC. Human operator: Li Botao.
Author/reviewer of this scope audit: ChatGPT, GPT-6 Astra Pro,
`/root/scope_review`. Task `cliff40-15`, Issue 149, PR 166;
Wilson--Majorana, existing gate B08.2.2.2.
Scientific input: `201720ebb3bd51c92b7aa53740ef96082a27a7e5`.
Observed current main: `61b897890d484965342668166e09c36be137a77f`.
PR166 API-reported base: `aac65b7e7e20d09d761487254c62fb962c06301c`.
Observation provenance: during publication review, `/root` obtained the
same current-main value from `/git/ref/heads/main`, `/branches/main` and
`/commits/main`; PR166 `base.sha` supplies the separate base observation.
This corrects the earlier labeling of that PR base as observed main.
Write scope: `continuation40p33/scope/` only.

This is an internal AI scope and structural audit. It proves no new
actual-model lower bound and changes no acceptance, weight, status or
credit. The first missing estimate is a quantitative lower bound for the
original mixed Ward determinant on a domain independently used for the
physical mass search, with adequate complete response estimates there.

The live Issue remains assigned to `lbotao399-stack`, open under the
existing task. Its latest handoff identifies the submitted input above.
I fetched the current ledger directly and independently matched the
restored local bytes to its live-tree Git blob
`263379052de7b2c03ce39afdf33997628013fb37`.

## 1. Exact existing leaf and the separation of obligations

The [current ledger](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/milestones/ledger.json)
gives B08.2.2.2 the following complete acceptance, verbatim:

1. Supply every remaining unchanged B08.2.2 acceptance clause. Establish that the absolute calibration and complete physical response bounds apply on the actual parameter domains used by the original mass-tuning argument and compatible trajectory, with cutoff dependence sufficient for those uses.
2. Relate these actual domains to the same physical prescription and simultaneous coupling data from B08.2.1. For the Wilson quotient, control the original normalized determinant and every necessary complete coefficient comparison on those domains after all independent integrations. A denominator-selected candidate interval, even with an absolute lower bound, does not establish this relation or sufficiency.
3. Retain all original parent route restrictions and equivalent-prescription options. No physical spectral gap, arbitrary global strip, compulsory bracket, exact root at every cutoff, fixed-terminal coordinate or extra C14/C15 theorem is added. The critical-root or physical-residual and trajectory conclusions remain assigned to B08.3-B08.5.

Its immediate parent explicitly says:

> The rest of original B08.2 conditioning on the actual tuning and trajectory domains. It does not itself require numerator signs, critical-root existence or the physical residual limit assigned to B08.3-B08.5. A small-domain theorem alone cannot close this atom.

Thus the leaf can be completed by a sufficient well-posedness theorem
without also proving actual mass roots, the physical residual limit,
the interacting trajectory, the full renormalized local output, or
supersymmetry restoration. Its estimates must nevertheless apply to
the independently specified search domains of that same construction;
renaming a determinant-selected interval as a tuning domain is insufficient.

The three later parts are distinct:

| Gate | Remaining conclusion |
|---|---|
| B08.3 | Actual per-regulator masses or sufficient physical residuals at the required simultaneous coupling data; its scope expressly excludes compatibility of all choices and the full critical source domain |
| B08.4 | Compatibility of those choices as one interacting trajectory with additive tuning and the original physical mass limit |
| B08.5 | Required critical locality and full-source domain, and identification of the physical soft mass in the complete renormalized output |

Consequently neither B08.2.2.2 nor B08.3 should be made to require the
whole interacting-trajectory theorem as an additional premise.
The accepted [map 1.3.0 refinement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/milestones/B08_refinement_1_3.md),
section 2, states this separation explicitly.

## 2. Why a positive auxiliary anchor does not establish this determinant

The original denominator is

\[
\delta=c_1\tau_2-c_2\tau_1,
\qquad \widehat\delta=Z_N^2\delta.
\]

The exact [full physical transfer formula](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md),
equation (17), already retains every transfer state, both thermal images,
the complete clovers, and both independent integrations. Its two gamma
readouts form a mixed expression with signed energy differences. It is
not the determinant of a positive same-source Gram matrix.

The stronger existing [thermal alignment obstruction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_relative/determinant/thermal_alignment_obstruction.md)
already rules out the proposed structural implication. It retains the
complete 4096-state thermal system, all four spinor coordinates, positive
transfer, thermal reflection, strictly positive spinor spectral matrices,
positive electric and magnetic fractions at each transition, and a
positive electric contact. Nevertheless its unchanged two-readout
determinant is negative at every prescribed period, and a rational
choice gives an exact zero. At that zero the second electric fraction is

\[
\frac{102275442211557}{2815219540234240},
\]

strictly between zero and one, while the electric contact remains
strictly positive. This is an imported auxiliary counterexample, not a
Wilson-field counterexample or a new calculation claimed here.

Its exact paired-transition formula identifies the missing information:
positive electric/full-current alignment does not control the energy
ordering of the electric fraction. A purported sum of positive exterior
squares derived from just those assumptions is therefore impossible.
An actual Wilson identity or inequality must control the extra signed
term. The fixed spinor traces cannot be replaced by a more favorable
auxiliary readout without proving physical equivalence.

The [original full-current Wronskian theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_signal/determinant/physical_current_discrete_wronskian.md)
does prove a genuine positive expression:

\[
c_1\partial_0^c c_1-c_2\partial_0^c c_2\ge0.
\]

It also gives its equality cases and the exact identity

\[
2\delta=c_1\partial_0^c c_1-c_2\partial_0^c c_2
                  +c_1b_2-c_2b_1.
\]

The [complete physical defect Gram estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_defect/gram/physical_defect_gram.md),
section 5, already bounds the last term by a positive complete-current
expression. The unresolved estimate is its strict smallness relative
to the Wronskian, together with a quantitative positive Wronskian scale.
The new complete-current and original-source upper bounds supply
neither of these lower or relative estimates. All their source terms
remain useful for upper-response control once a relevant domain is proved.

## 3. Recommended concrete target: conditioning on a numerator search

A narrower sufficient target uses the existing exact Ward identities
before proving a root. Equation (18) of the Wronskian theorem gives

\[
\begin{pmatrix}c_1\\c_2\end{pmatrix}\frac{P}{Z_N^2}
+\begin{pmatrix}\partial_0^c c_2\\\partial_0^c c_1\end{pmatrix}\delta
=\begin{pmatrix}\tau_1\\\tau_2\end{pmatrix}
 (c_1\partial_0^c c_1-c_2\partial_0^c c_2).
\]

The reverse triangle inequality therefore gives the following exact
corollary, with all quantities still belonging to the original two
readouts:

\[
\begin{aligned}
|\delta|\sqrt{|\partial_0^c c_1|^2+|\partial_0^c c_2|^2}
\ge{}&
(c_1\partial_0^c c_1-c_2\partial_0^c c_2)
\sqrt{|\tau_1|^2+|\tau_2|^2}\\
&-\frac{|P|}{Z_N^2}\sqrt{|c_1|^2+|c_2|^2}.
\end{aligned}
\]

This is a consequence of already proved identities, not new completion
credit. It suggests a specific proof target: on an independently fixed
mass-search domain and the prescribed logarithmic coupling family,
prove an explicit positive lower bound for the first product on the
right and sufficient explicit upper bounds for the two square-root
factors multiplying the residual and determinant. One can then give a
numerical numerator tolerance that makes the right side positive.
Every mass passing that numerator tolerance has a proved original
determinant margin. Complete mass, coupling and source responses, with
cutoff losses sufficient for the chosen search, must then be bounded on
that same domain; the displayed inequality alone does not supply them.
Existence of a mass passing the tolerance remains the separate B08.3 task.

This route does not require a signed determinant theorem on an arbitrary
larger strip, a numerator sign theorem, or a full current-mixing theorem.
It does require new actual-model lower information: in particular the
original electric-response pair must not vanish at the necessary scale.
Positive electric contact alone does not establish that mixed response.
The necessary lower bounds cannot be named after unknown current values
and treated as proved constants. A domain based on measured determinant
peaks would return to the already completed candidate-domain theorem.

An alternative algebraic route would prove quantitative separation of
the original numerator and denominator zeros on that same independently
chosen search interval, for example through a proved polynomial identity
with an explicit nonzero scalar remainder and bounded coefficients.
No such resultant or separation supplier is currently established. The
[complete numerator analysis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/full_ward_numerator_calibration.md),
section 4, proves that degree, leading coefficients and the Ward algebra
alone do not exclude common zeros. Genericity is not a quantitative
physical anchor.

For either route, the final theorem must explicitly keep the original
normalization, all source degrees and contacts, both independent
integrations in each determinant product, and the same simultaneous
coupling data. A proposed equivalent mass prescription additionally
requires an actual equivalence proof; a new auxiliary Gram definition
is not that proof.

## 4. Existing weights and alternative gates

Exact recursive summation of the inspected ledger gives 81 atomic gates,
42 incomplete Wilson leaves, total weight 100, and score

\[
\frac{1008}{25}=40.32.
\]

The smallest incomplete leaf is B08.2.2.2, with weight
`4/50=2/25`; completing it would give

\[
\frac{1008}{25}+\frac2{25}=\frac{202}{5}=40.40.
\]

The next three incomplete leaves are B08.3, B08.4 and B08.5, each
of weight `1/5`. Every other incomplete Wilson leaf has weight at
least one. B09 requires the common trajectory; C18 requires normalized
source control along the actual induction; the remaining one-point
continuum and charge gates require their stated continuum or operator
objects. None is materially nearer merely because its formal identity
is available. No unchanged `1/100` leaf can produce exactly 40.33.

The current two-moment and direct-source theorems are substantive
inputs, but their currently proved domains do not supply the new lower
estimates in section 3. This audit makes the narrower B08.2.2.2 target
explicit; it does not claim that target has been met or that the full
B08 trajectory is required before this conditioning leaf can be met.
