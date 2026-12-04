# Native heavy rectangular AP magnetic strip and midpoint mask, on two fixed fields

This is a physical-operator regression on the actual spatial lattice 36³, Nt=36 and 38, native adjoint Wilson–Majorana m=−1/2. It is not the plaquette sandbox. Fix all links to identity except the direction-1 bond 2e₁→3e₁ at every temporal slice, with constant Cartan quaternion q_k=(k²−1+2k n)/(k²+1), k=20 or 40. Gauge fields are periodic, fermions AP. Strip centers are 2 and 14 (bare arcs 10 and Nt−14), with both native summed magnetic clover ends, all magnetic planes and the original split-spin reader. The full electric source is zero: opposite oriented temporal leaves each complete to identity on this static bond. Summed magnetic source is supported on the bond's two ends and their relative ±e₂ and ±e₃ sheets; its color is exactly n. All charged modes propagate in the sea, but the open clover inverse is the unmodified AP neutral inverse. No flat-clover substitution.

At the actual long-arm midpoint slice 26 (Nt=36) or 27 (Nt=38), choose the spatial 12 plaquette from 2e₁, and the positive mask P=1_{(1−Tr_f U_p/2)/2>1/500}. This reads 1 on k=20 (1/401) and 0 on k=40 (1/1601). Thus the masked/complementary sampled integrands are separated nontrivially on two actual nonzero marked backgrounds. The mask uses only a positive real gauge multiplier, not the absence of an AP seam or an altered inverse. Static time necessarily does not by itself test which midpoint was read; placement is fixed by genuine strip support as above.

## Rectangular native contraction and charged determinant

For each AP p₀=(2r+1)π/Nt and spatial p_i=2πr_i/36, let A=7/2−∑_{μ=0}³ cos pμ, D=A²+∑μ sin² pμ. Set v(p)=2(1+cos p₁)(sin² p₂+sin² p₃). The literal native magnetic dipoles (see WARD_N36_EQUAL_PF_REFLECTION_ORBITS.md for the original independent word/spin replay) give
\[
 G_\sigma^{BB}(h)=\frac{\sin^2\epsilon}{2N_t 36^6}
   \sum_{p_0,\mathbf p}\frac{v(p)\,[A\cos(h p_0)+\sigma\sin p_0\sin(hp_0)]}{D}.
\]
The extra 36³ spatial normalization is the bilateral source convention. This coefficient uses the full clover dipoles and all momenta, and evaluates h=11,12,13. The sign of either reader is not PSD evidence for a conditioned field.

For the full charged sea, let a=36⁻³∑(A cos p₁−sin²p₁)/D and b=36⁻³∑ sin p₀/D at a fixed p₀. The known charged selected matrix on one bond has two directional spin-endpoint entries, each double-degenerate. Time invariance diagonalizes the earlier full selected update on the **actual** AP basis. Its two-by-two scalar block is I+diag(c,\bar c)[[a,−i b], [−i b,a]], with c=1−e^{2i ε} (either simultaneous conjugation convention gives the same determinant). Its determinant is |1+ca|²+|c|²b²>0. The full charge multiplicity and positive oriented Pfaffian sheet therefore give p/p_flat=∏_{AP p₀} (|1+ca|²+|c|² b²)², where p_flat is the correctly different flat Pfaffian on each rectangle. The positivity of the Pfaffian branch also follows by convex angle interpolation, since the original heavy free inverse has norm ≤2 and the static one-bond perturbation has norm ≤4 sinε, with 8 sinε<1. This is a gauge-local relative sea ratio, not Z38/Z36. The original signed undivided marked factor relative to p_flat multiplies the displayed G by this Pf ratio. A production sample multiplies in addition by the Wilson weight from energy 4Nt(1−cos ε), and uses the common original vacuum Z36 and padding norm L² instead of independently normalizing the marked samples. No unrestricted vacuum or physical Gram, and no sign or score claim.

The adjacent integer-arithmetic interval replay also computes the deliberate periodic fermion-seam comparator; both magnetic spin rows distinctly differ from AP at both Nt. The Nt=36 k=20 magnetic row and charged sea independently reproduce the exact prior native row and the same all-time profile evaluated by the original 72×72 interval determinant. The stencil signs and gauge coupling are unchanged across the rectangles; only the physical temporal extent and momentum mesh change.

| Nt | k | mask | p/p_flat | divided BB(12), spin + | divided BB(12), spin − |
|---:|---:|---:|---:|---:|---:|
|36|20|1|0.9324144943329553155|1.321407275718826e−13|−2.253992197226514e−13|
|36|40|0|0.9826056352789897965|3.315910244149608e−14|−5.656118256917357e−14|
|38|20|1|0.9287966236349817423|1.321330198382079e−13|−2.253971649433663e−13|
|38|40|0|0.9816482021516963815|3.315716827982459e−14|−5.656066694739623e−14|

A direct run of the independent original time-domain 72×72 charged selected determinant on the constant profile contains the Nt=36 k=20 sea result in [932414494332955315530801886387800297506590382341,932414494332955315530801886387800297506590398716] ×10⁻⁴⁸. All runtime comparisons use the integer enclosures, not the rounded numbers displayed above.
