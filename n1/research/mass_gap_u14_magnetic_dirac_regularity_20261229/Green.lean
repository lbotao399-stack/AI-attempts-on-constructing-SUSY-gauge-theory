import Regularity.Differential
import Regularity.Mean

/-!
# Green's identity and the pointwise Dirac equation on the smooth representative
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


variable {u v : Vec → Fiber} {ε : ℝ}

theorem Test.green (p : Test u) (q : Test v) (ε : ℝ) :
    (∫ x, pairing u (D ε v) x ∂unitMeasure) +
    (∫ x, pairing (D ε u) v x ∂unitMeasure) = 0 := by
  have t (i : Fin 4) (_ : i ∈ Finset.univ) :
      Integrable (fun x => fderiv ℝ (current u v i) x (e i)) unitMeasure :=
    on_cell ((contDiff_infty_iff_fderiv.mp (smooth_current p q i)).2.continuous.clm_apply
      continuous_const)
  have a : Integrable (pairing u (D ε v)) unitMeasure :=
    on_cell (p.smooth.continuous.inner (q.dirac ε).smooth.continuous)
  have b : Integrable (pairing (D ε u) v) unitMeasure :=
    on_cell ((p.dirac ε).smooth.continuous.inner q.smooth.continuous)
  rw [←integral_add a b]
  simp_rw [←p.divergence q ε]
  rw [integral_finset_sum _ t]
  exact Finset.sum_eq_zero fun i _ => derivative_zero (current_period p q i)
    (smooth_current p q i) i

theorem Test.detect (p : Test u) (b : (∫ x, pairing u u x ∂unitMeasure) = 0) :
    u = 0 := by
  have t : (∫ x, ‖u x‖^2 ∂unitMeasure) = 0 := by
    apply Complex.ofReal_injective
    rw [←integral_complex_ofReal,Complex.ofReal_zero]
    simpa only [pairing,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      using b
  have r := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (‖u x‖))
    (on_cell (p.smooth.continuous.norm.pow 2))).mp t
  refine Measure.eq_of_ae_eq (μ:=volume) ?_ p.smooth.continuous continuous_const
  apply ae_periodic (P:=fun x => u x = 0)
  · intro x i
    rw [p.seam x i,map_eq_zero_iff _ (fiber_injective _)]
  filter_upwards [r] with x q
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp q)

theorem Weak.strong (h : Weak ε u) (p : Test u) : D ε u = 0 := by
  apply (p.dirac ε).detect
  have b := p.green (p.dirac ε) ε
  change (∫ x, ⟪u x,D ε (D ε u) x⟫_ℂ ∂unitMeasure) + _ = 0 at b
  rwa [h.annihilate _ (p.dirac ε),zero_add] at b

theorem Test.weak (p : Test u) (b : D ε u = 0) : Weak ε u := by
  have m : MemLp u 2 unitMeasure := by
    obtain ⟨c,a⟩ := (isCompact_Icc (a:=(0:Vec)) (b:=1)).exists_bound_of_continuousOn
      p.smooth.continuous.continuousOn
    letI : IsProbabilityMeasure unitMeasure := unitMeasure_probability
    refine (memLp_const c).mono' p.smooth.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_cell] with x hx
    exact a x (in_box hx)
  refine ⟨m,fun v q => ?_⟩
  have g := p.green q ε
  rw [b] at g
  simpa only [pairing,Pi.zero_apply,inner_zero_left,integral_zero,add_zero] using g

#print axioms XuGap.MagneticGrid.Regularity.Test.green
#print axioms XuGap.MagneticGrid.Regularity.Test.detect
#print axioms XuGap.MagneticGrid.Regularity.Weak.strong
#print axioms XuGap.MagneticGrid.Regularity.Test.weak

end XuGap.MagneticGrid.Regularity
