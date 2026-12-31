# From a countable set of lattice readings to the boundary

This route takes signed measurements as input, without choosing candidate
moments. All theorem names below are relative to `ChargeLimit.Reconstruction`.
The first conclusion concerns tempered distributions with a frequency
restriction. Positivity and the remaining field identities enter separately.

## A precise estimate at one order

Fix an ordered label list $\ell$ of length $k$, including $k=0$. Let $E$ be
the complex Schwartz space on the $k$ momenta. For each smooth compact test
$f$ supported in the strict time chamber, [wick_test](ChargeLimit/WickTest.lean)
supplies $\phi_f\in E$. Every restricted continuous complex functional $F$
satisfies

$$
 F(\phi_f)=\int f(x)\,\operatorname{factor}(\ell)
                 \,(\operatorname{continuation} F)(\operatorname{euclidean} x)\,dx .
$$

The factor contains precisely the phases for the temporal components. The
choice of $\phi_f$ precedes the choice of $F$. Denote by $B$ the algebraic
span of $(g\circ p_n)\psi$, where $p_n$ is the suffix momentum, $\psi\in E$,
and $g$ vanishes on [allowed](ChargeLimit/TailSpectrum.lean) at cut $n$.
The allowed set is the forward cone for positive cuts and the singleton
zero at the total cut. [Restricted](ChargeLimit/SpectralMultiplier.lean)
means precisely that $F$ vanishes on $B$. Set support at total momentum
zero alone could allow normal derivatives of delta. The multiplier condition
gives the stronger [total frequency identity](ChargeLimit/TotalFrequency.lean).

For a table $D$, [Envelope](ChargeLimit/OrderedGraph.lean) requires, for
one continuous seminorm $p$ per label list,

$$
 \left|\sum_i c_iD(\ell,f_i)\right|
 \ \le\ p\!\left(\sum_i c_i\phi_{f_i}+b\right)
 \qquad(b\in B)
$$

for every finite complex combination. There is no common order bound.
Consider the subspace spanned by $(\phi_f,D(\ell,f))$ and $(b,0)$. The
estimate makes its first projection injective. Complex Hahn–Banach extends
the second coordinate as a continuous linear functional dominated by $p$.
This proves [sample_iff](ChargeLimit/OrderedGraph.lean), including exact
compatibility with all linear relations, even when $p$ has a kernel.

The ordered readings determine this functional uniquely by tube continuation,
shifted distributional boundary values and Fourier inversion.
[Realizes.momentum](ChargeLimit/EnvelopeBoundary.lean) identifies it with
`D.momentum ℓ`. [Envelope.regular](ChargeLimit/EnvelopeBoundary.lean) proves the
analytic and boundary clauses, including integrability at every positive
height. Conversely a regular table with spectral moments obeys the estimate.

## Countably many numerical bounds

Write $A_m(f)$ for the literal `Paper.latticeCorrelation` at regulator index
$m$. Replace the left side of the estimate above by
$\limsup_m|\sum c_iA_m(f_i)|$. [Asymptotic](ChargeLimit/AsymptoticEnvelope.lean)
uses the equivalent eventual inequalities with arbitrarily small positive
slack. The cutoff may depend on the finite combination, the offset and
the slack. Nothing requires the finite lattices to have continuations.

For a sequence with the article's scaling conditions,
[counted_bounds_iff](ChargeLimit/CountedEnvelope.lean) proves equivalence to
[CountedBounds](ChargeLimit/ProbeCodes.lean) with the following two parts.

1. On each compact panel of the ordered chamber, bound the countable
   [dense samples](ChargeLimit/ChamberDense.lean) uniformly in $m$ by a
   natural multiple of a finite sum of test seminorms. The bound can depend
   on the panel and label list.
2. For each label list choose $p$ to be a natural multiple of a finite maximum
   of Schwartz seminorms on **momentum** tests. For every finite set of sample
   indices and every vector in a fixed countable dense sequence of coefficients,
   check the upper limit estimate with right side
   $\inf_{b\in B}p(\sum c_i\phi_{f_i}+b)$. The constants are independent
   of the measurements. [ProbeCost](ChargeLimit/ProbeCost.lean) and
   [ProbeCodes](ChargeLimit/ProbeCodes.lean) prove necessity.

For sufficiency, a putative violation on a general test persists along some
subsequence. Part 1 permits a further common extraction on all panels.
On that subsequence, fix $b$ first and extend the limiting inequalities by
continuity in the finite coefficient vector. Apply Hahn–Banach with the
same $p$ to the countable sample graph enlarged by the offset subspace.
Both the limit and the reconstructed reading are continuous on each panel,
so equality on samples suffices. This contradicts the violation. See
[ProbeExtension](ChargeLimit/ProbeExtension.lean),
[ProbeRealization](ChargeLimit/ProbeRealization.lean) and
[CountedEnvelope](ChargeLimit/CountedEnvelope.lean).
This argument requires no continuity of the particular choice $f\mapsto\phi_f$.

Consequently `CountedBounds.extract` gives one subsequence converging on
all orders and tests, with the envelope. These are countably many
mathematical tests on measurements. The infima over $B$ and density choices
can be noncomputable. The result supplies no finite verification procedure.

## Convergence and local recovery

At each order choose any open region meeting the chamber and countably
many dense centers in its intersection with the chamber.
[Sampled](ChargeLimit/CountedEnvelope.lean) adds to scaling and the two bounds
only the Cauchy property of readings of shrinking mollifiers at each center.
Arbitrarily large width indices suffice at each center. The indices may
depend on the center and labels. [sampled_iff](ChargeLimit/CountedEnvelope.lean)
is an equivalence with full signed convergence and the envelope.

The key uniqueness argument uses only one complex variable. Vanishing
against the selected mollifiers gives vanishing of the continuation at
the centers. Continuity gives the open patch. Along each chord from this
patch to another chamber point, the identity theorem on the connected
segment gives vanishing at the other endpoint. See
[PatchIdentity](ChargeLimit/PatchIdentity.lean). Separation by continuous
functionals then implies density of the frequency tests carried by converging
columns. [CauchyColumns](ChargeLimit/CauchyColumns.lean) uses the single
seminorm and a three-term estimate to pass from this density to convergence.

For each boundary word, [Patch.formula](ChargeLimit/PatchFormula.lean)
chooses finite coefficient arrays $q_n$ independently of all correlations,
for use on the same countable collection $f_i$ of localized mollifiers.
[Sampled.decoded_eq](ChargeLimit/LocalDecode.lean) proves

$$
 D.\operatorname{moment}(w)
    =\lim_n\lim_m\sum_i q_n(i) A_m(f_i).
$$

Both limits exist in the indicated order. No bound on the growth of the
coefficient arrays or stability under measurement noise is inferred.
[Patch.determines](ChargeLimit/LocalDecode.lean) shows that these readings
determine the whole ordered table within the envelope class.

## What is needed for the article target

[charged_law_iff](ChargeLimit/DecodedLaw.lean) adds local moment identities,
projected adjoint bounds and the countable Ward tests on the decoded list.
This is equivalent to a law of Wightman sectors with essentially bounded
individual word readings and one common charge triple, with the signed
lattice limits in the mean. It does not assume a candidate boundary theory.
`Charges.construct` adds the separated short-distance comparison and gives
`Paper.SuperYangMills`. The alternative `Sampled.construct` uses the finite
Ward batches with the spectral moment tests. `CountedBounds.construct` takes
the short-distance comparison on the regulators and the remaining scalar
tests on convergent subsequences.

These implications do not prove the estimates for the interacting
Pfaffian-weighted measure. In particular the momentum bound in part 2
is a substantial additional hypothesis beyond ordinary compact-panel
bounds on the ordered tests.
