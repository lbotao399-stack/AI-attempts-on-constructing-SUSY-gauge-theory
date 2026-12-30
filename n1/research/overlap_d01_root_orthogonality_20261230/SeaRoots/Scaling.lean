import SeaRoots.Bundle

/-! Complex root coefficients and the squared weight in the price. The second row is conjugate-linear. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)


theorem mixed_scale (z b : ℂ) (f w : Family s) :
    mixed s (z • f) (b • w) = z * star b * mixed s f w := by
  have e (U : Field s) :
      weight s (z • f) (b • w) U = z * star b * weight s f w U := by
    simp only [weight,pairing,Pi.smul_apply,star_smul,Matrix.mulVec_smul,
      smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  unfold mixed
  simp_rw [e]
  rw [integral_const_mul,mul_div_assoc]

theorem scale_cont {f : Family s} (z : ℂ) (hf : Continuous f) : Continuous (z • f) :=
  show Continuous (fun U => z • f U) from continuous_const.smul hf

include hs in
theorem price_scale (z : ℂ) {f : Family s} (hf : Continuous f) :
    budget s (z • f) = ‖z‖ ^ 2 * budget s f := by
  rw [← mixed_diag hs (scale_cont z hf),← mixed_diag hs hf,mixed_scale,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul]

variable {ι : Type*} {k : ι → Label s.reference.geometry.n}

include hs in
theorem price_orthogonal (I : Finset ι) (hk : Function.Injective k) (z : ι → ℂ)
    {f : ι → Family s} (hf : ∀ i, Continuous (f i)) (rf : ∀ i, Rooted (k i) (f i)) :
    budget s (∑ i ∈ I, z i • f i) = ∑ i ∈ I, ‖z i‖ ^ 2 * budget s (f i) := by
  rw [price_split hs I hk (f:=fun i => z i • f i) (fun i => scale_cont (z i) (hf i))
    (fun i => scaled (z i) (rf i))]
  exact Finset.sum_congr rfl (fun i _ => price_scale hs _ (hf i))

#print axioms XuGap.SeaRoots.mixed_scale
#print axioms XuGap.SeaRoots.scale_cont
#print axioms XuGap.SeaRoots.price_scale
#print axioms XuGap.SeaRoots.price_orthogonal

end XuGap.SeaRoots
