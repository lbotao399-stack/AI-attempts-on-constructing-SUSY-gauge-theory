# C14 original reflection blocks: exact coherence gate across distinct adjoint histories

Keep the original positive **thermal transfer**, not the absolute Pfaffian measure. For even N=2L use the [original Gauss-projected canonical transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L28-L94), T=(vF_m)^(1/2)K(vF_m)^(1/2), or the equivalent fixed-hopping representation with the corresponding conjugated slice observables. At t=−m in the real bare cap, Z=Tr T^(2L)>0 is the original signed thermal trace. The observation class here is an actual collection of multiplication projectors for **gauge-invariant adjoint spatial bins** (e.g. a finite partition by coarse adjoint-loop data); it is neither conditioning on a fundamental lift nor an arbitrary fermion-source insertion.

Partition one half-history into the cylinder sequences α=(a_1,…,a_L), using physical multiplication projectors E_a at each of L slice cuts. Their finite partition has Σ_a E_a=I. Define a Hilbert–Schmidt half kernel by

    B_α=T^(1/2) E_(a_L) T E_(a_(L−1)) T ... T E_(a_1) T^(1/2).

There are L−1 inner T factors. T^(1/2) is Hilbert–Schmidt at each fixed original cutoff (positive Wilson convolution trace class; spatial/Fock multipliers bounded). All bins and ordering can be fixed before differentiating. Summing B_α gives T^L exactly. The conditioned signed amplitude on the concatenation of α with reflected β is precisely

    M_(αβ)=Tr(B_β* B_α).

The half powers coalesce by cyclicity into the original 2L transfer factors; reversed projectors are the actual reflected cuts. The conditioning averages over different adjoint backgrounds and is not constant on a center fiber. Thus M is an honest Hermitian positive-semidefinite Gram on these cylinder bins, and Z=Σ_(αβ) M_(αβ)=||Σ B_α||_HS². If complex insertions were used one would explicitly take real oriented amplitudes at the end; the absolute-value bound below is unchanged.

**What this buys.** Total variation seen by these finite reflected histories is bounded by

    Σ_(αβ)|M_(αβ)| ≤ (Σ_α ||B_α||_HS)² =: D_half .
    Σ|M|/Z ≤ 1/κ_half,     κ_half=||Σ_α B_α||_HS² / D_half ∈ (0,1].

This is a concrete falsifiable *sufficient* reflection route. Instead of a global Pfaffian pressure comparison, supply a cutoff-uniform lower bound on κ_half for original half kernels as bins are refined and the admissible mass/coupling varies, or a sharper uniform sectorwise angular/coherence bound if this one is too strong. The denominator is still original signed Z. There is no worst-case Pfaffian replacement in the inequality.

**Boundaries and falsifiers.** Reflection positivity alone supplies no κ_half. For two abstract one-dimensional half vectors 1 and −1+ε, M is positive semidefinite, its diagonals are nonnegative, Z=ε², and Σ|M|=(2−ε)². This example is only a falsifier of the inference from Gram positivity, not a negative Wilson configuration. Even if bins are made arbitrarily fine over *spatial* adjoint data, total variation for the omitted temporal-link/other fine conditional variables is not bounded by that of their projection; inequality is the opposite (conditional signed cancellation lowers projected variation). Therefore this proof does not cover full-space vacuum variation until an actual reflected conditioning covering the whole compact gauge σ-algebra is available. For canonical source minors one needs original operator/source realizations on both halves and weighted control of their marked half norms; ordinary gauge-bin positivity does not produce these. Positivity of adjoint conditional averages, if found for some bins, would still not justify interchanging conditioning and absolute value for all original coefficients.

Minimal actual readout: fixed regulator, original center-plus-adjoint backgrounds with reflections, original trace-normalized half kernels, and the dimensionless ratio κ_half (or a sharper measured sum of absolute overlaps). This spells out precisely what a reflection-based C14 supplier must establish beyond positivity, and does not infer such a bound on t≈g²≈1/log N.

### Exactly what a refinement must recover

Take the original positive gauge reference \(\lambda=w\,dH\), with real integrable Pfaffian \(P\); no change to the signed measure. An observed gauge σ-algebra \(\mathcal F\) sees exactly the variation \(\int|\mathbb E_\lambda[P\mid\mathcal F]|\,d\lambda\), using the corresponding normalized conditional expectation. Indeed its projected signed density relative to the projected positive reference is the conditional expectation. If \(P_+\) and \(P_-\) are the positive and negative magnitudes, the missing variation is exactly
\[
  2\int\min\left(\mathbb E_\lambda[P_+\mid\mathcal F],
                       \mathbb E_\lambda[P_-\mid\mathcal F]\right)d\lambda.
\]
Thus sign sufficiency, not pointwise reconstruction of the whole Pfaffian, is the exact condition for equality: one conditional sign magnitude must vanish almost surely. For increasing observable algebras the variation increases to that of their joint σ-algebra (conditional Jensen and \(L^1\) martingale convergence). Merely refining spatial bins does not establish sign sufficiency: the retained seam holonomy and mixed spacetime links have no proven sign-independent conditional law. Their recovery would need an original reflected boundary/transition decomposition, not a multiplication projector assumed to act on the Gauss singlet space. The same argument must be rerun with the exact ordered source coefficient rather than the vacuum Pfaffian; it does not license keeping the unmarked half-kernel bound.
