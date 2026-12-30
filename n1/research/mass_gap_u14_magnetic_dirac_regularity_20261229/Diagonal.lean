import Regularity.NoBlind

/-!
# A nonzero weak mode has positive diagonal response to every nontrivial positive source
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


variable {ε : ℝ} {X Y : HCell} {f : Vec → ℝ}

theorem positive_diagonal (h : X ∈ weakSpace ε) (b : X ≠ 0)
    (c : Continuous f) (q : ∀ z, 0 ≤ f z)
    (m : ∃ z ∈ Set.Icc (0:Vec) 1, 0 < f z)
    (a : ∀ᵐ z ∂unitMeasure, Y z = (f z : ℂ) • X z) :
    0 < (⟪X,Y⟫_ℂ).re := by
  let F : Vec → ℝ := fun z => (⟪X z,Y z⟫_ℂ).re
  have i := MeasureTheory.L2.integrable_inner (𝕜:=ℂ) X Y
  have v : (⟪X,Y⟫_ℂ).re = ∫ z, F z ∂unitMeasure := by
    rw [MeasureTheory.L2.inner_def]
    exact (integral_re i).symm
  have e : ∀ᵐ z ∂unitMeasure, F z = f z * ‖X z‖^2 := by
    filter_upwards [a] with z hz
    dsimp only [F]
    rw [hz,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change ((f z:ℂ)*(‖X z‖:ℂ)^2).re = _
    rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  have n : 0 ≤ᶠ[ae unitMeasure] F := by
    filter_upwards [e] with z hz
    exact hz.symm ▸ mul_nonneg (q z) (sq_nonneg ‖X z‖)
  rw [v]
  refine lt_of_le_of_ne (integral_nonneg_of_ae n) ?_
  intro g
  have t := (integral_eq_zero_iff_of_nonneg_ae n i.re).mp g.symm
  apply b
  apply Lp.ext
  refine (((hilbert_weak _ _).mp h).detect c m ?_).trans (Lp.coeFn_zero Fiber 2 unitMeasure).symm
  filter_upwards [e,t] with z hz tz
  exact hz.symm.trans tz

#print axioms XuGap.MagneticGrid.Regularity.positive_diagonal

end XuGap.MagneticGrid.Regularity
