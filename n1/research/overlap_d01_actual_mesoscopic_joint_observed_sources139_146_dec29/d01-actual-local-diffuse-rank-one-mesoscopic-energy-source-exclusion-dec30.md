# Original source-paid mesoscopic local diffuse rank-one low exclusion

Research extension of accepted packet134. No global density cap V^-1
required, no global weak field or all-cell fourth-moment assumption.
Still pure Weyl real rank-one paired color wave, now local diffuse
density scale. Same physical fitted AP overlap and exact #1591
Tails(6) source, #1592 actual commutator localization, packet129
filtered cells and 131/132 transfer/weighted gradient.

## 1. Stronger energy cells at permissible size

Fix γ>.8, e.g. γ=.9, and let U=ceil y^γ. Partition actual fine
lattice into rectangles with sides in [U,2U] (or deterministic
overlapping balls/rectangles of comparable growing lattice size).
The actual finite-stencil bounded p(x)² of packet132 has
E0 p(x)²≤C g² by exactly the original pure tilt/corner-pressure
argument of accepted134, translation invariance. On each cell take
its deterministic normalized average, coefficient max≤U^-4
(or fixed multiple U^-4, adjust scale by fixed factor). Use
Tails(6) with u~U, R=u^2.5, SHRINKING deviation δ_N=c g²~y^-1,
integer n'=floor(δ_N R/8). Then

 δ_N R ~ y^(2.5γ−1) ≫ y ~ logM,
 Q³u=y^(γ+o(1))=o(δ_N R) since 1.5γ>1.

Thus its proof yields actual absolute source tail
exp(−c y^(2.5γ−1)), and union of all O(M^4) such cells, or
all translated fixed boxes of a polynomial number of radii
≥U, preserves rapid exponential in y^(2.5γ−1).
The exact same raw coordinate/height prefactors of Tails(7)-(8)
are paid. One divisor. This is original quantitative local
quadratic energy upper bound, not local quartic moment at
the much smaller u≈y^.45 of packet133.

On the retained histories every energy cell C satisfies
                     Σ_(x∈C) p(x)² ≤ C g² |C|.           (1)
For w(x)²=exp-convolution p² as in132, the same (1) holds
for sums of w² over each cell, up to fixed constant: for nearby
cells use bounded number and equal size; further cells get
exponential distance from convolution (adjust using blocks
of side U and sum exp−cU distance). Alternatively apply actual
exponential kernel row sums to adjacent margin and exponentially
small tail times bounded p².

## 2. Local diffuse density condition and gradient

Let pure Weyl real rank-one v have norm1 and ||Dv||=o(g).
Suppose for each energy cell

        sup_(x∈C)|v_x|² ≤ P |C|^-1 m_C,     m_C≥0,
                Σ_C m_C≤C0,    P≤C g^-ε, ε<.2.           (2)

This is an explicit local shape condition; m_C may be e.g.
mass in that cell plus its fixed adjacent neighbors (bounded
total), or a deterministic/eigenstate-specific normalized
envelope. It permits any distribution of mass between cells,
not necessarily positive mass everywhere or volume diffuse.
By (1)-(2),
  Ω(v)²≤C P g², G(v)≤C g√P
from actual132, so in the smaller filtered cells
u=ceil y^.45≈g^-.9, u G=o1. Good filtered mass ≥c by
packet131 scalar cell Poincare.

As in131 choose patch radius m=C log(1/g), θ=g^α with
.5<α<1−ε/2. Failed weak-patch sites in any energy cell C
number at most C m⁴ times count of p>θ sites in adjacent
energy cells, hence fraction≤C m⁴ g²/θ² by (1).
Use (2) to bound bad-root v mass ≤C P m⁴ g²/θ²=o1.
Restrict exact131 patch transfer F to weak roots. It gives
g times the surviving good filtered mass ≤
 C||Dv||+poly(m)(G²+θG+θ²+exp-tail)=o(g), contradiction.
All actual root-dependent colour gauges used only inside the
previous already verified patch norm calculation, no new
source change.

## 3. Actual broad localized example

Alternatively a single unit low v concentrated in B_R(z) with
R≥U, R at most fixed power of y (or any deterministic selected
growing physical lift supporting same translated-box family),
tail norm o(1), and actual on B_{3R} site cap
                   |v_x|² ≤ P/R^4
with same ε<.2. Apply true commutator cutoff χ as #1592,
w=χ v, support B_{3R}, norm→1, ∥Dw∥≤∥Dv∥+C/R=o(g)
since R≫g^-1. Exact pure chirality/real rank-one preserved.
Use all translated energy boxes at scale comparable R from §1:
on B_{4R} global p² action≤C g²R^4, and Ω tail from farther
faces exponentially small by uniform collar. Thus Ω(w)²≤C P g²
from the local site cap directly (or construct m_C in (2)
by taking proportional cell volume/R^4 on intersecting cells).
Rough-patch mass bound similarly from enlarged B_{4R}, and
same contradiction. This is a source-paid exclusion at a
mesoscopic or broad localized scale without global diffuseness.

If an approximate real rank-one part has orthogonal color residual
norm o(g), remove it and use bounded D as in134; local cap is preserved.
No inference that actual near-resonant mode has this shape or near-real
rank-one distance, no control of spikes violating (2), no general
sharp low-tail or score. In particular energy cell threshold exponent
γ>.8 is much larger than #1592 small localized magnetic radius
y^γ' with γ'<1/4: the intermediate localization/spike regimes
and mixed-color low modes remain hard. The original source facts are
only the actual large-cell quadratic mean and filtered lower floor,
not all-cell quartic concentration at smaller cells.
