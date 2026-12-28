import D4Bridge.CurrentStress

/-! The mixed current changes sign under the adjoint and the imaginary
normalization cancels that sign. The trace correction is real. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] {F : PointMultiplet S V τ}
    {M : V →ₛₗ[starRingEnd ℂ] V} (h : FieldDagger F M)

include h in
theorem pair_dagger (x y : SpinSlot) : M (currentPair F x y) = -currentPair F x.swap y.swap := by
  simp only [currentPair,map_sub,h.pair,h.derivative,h.current,Prod.fst_swap,Prod.snd_swap]
  linear_combination (norm := module) F.mixed y.2 y.1 (F.J x.2 x.1)

include h in
theorem stress_dagger (κ : ℝ) (x y : SpinSlot) :
    M (currentStress F κ x y) = currentStress F κ x.swap y.swap := by
  simp only [currentStress,map_smulₛₗ,map_add,pair_dagger h,map_inv₀,map_mul,
    map_ofNat,Complex.conj_I,Complex.conj_ofReal,mul_neg,neg_mul,inv_neg,
    ← neg_add,neg_smul,smul_neg,neg_neg]

include h in
theorem trace_dagger (κ : ℝ) : M (traceCorrection (currentStress F κ)) =
    traceCorrection (currentStress F κ) := by
  simp only [traceCorrection,map_neg,map_add,map_sub,stress_dagger h,Prod.swap_prod_mk]
  abel

include h in
theorem fz_dagger (κ : ℝ) (x y : SpinSlot) :
    M (fzStress F κ x y) = fzStress F κ x.swap y.swap := by
  have hm : spinMetric x.swap y.swap = spinMetric x y := mul_comm _ _
  rw [fzStress,map_add,stress_dagger h,map_smulₛₗ,trace_dagger h,spinMetric_map,fzStress,hm]

#print axioms XuGap.NativeSchwartz.pair_dagger
#print axioms XuGap.NativeSchwartz.stress_dagger
#print axioms XuGap.NativeSchwartz.trace_dagger
#print axioms XuGap.NativeSchwartz.fz_dagger
end XuGap.NativeSchwartz
