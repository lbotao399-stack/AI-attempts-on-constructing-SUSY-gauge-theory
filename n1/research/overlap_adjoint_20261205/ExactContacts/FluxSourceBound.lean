import ExactContacts.FluxAverageSource
import ExactContacts.WarmPair

/-! # A finite roughness bound from the first moment of the deficit per site -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

attribute [local instance] Radial.linkProb
variable (b : Geometry) (F : Config b.n → ℝ)
  (h : ∀ d A, F (move d A) = F A) (u : Continuous F) (w : ∀ A, 0 ≤ F A)

include u w in
theorem source_rough (s : Finset (Site b.n)) {t : ℝ} (ht : 0 ≤ t) :
    t^2 * (∫ A in rough true s t, F A ∂linkMeasure b.n) ≤
      2 * ∫ A, window true s A * F A ∂linkMeasure b.n := by
  have a := u.integrable_of_hasCompactSupport (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  have r : Integrable (fun A => window true s A * F A) (linkMeasure b.n) := by
    simp only [window,Finset.sum_mul]
    exact integrable_finset_sum _ fun x _ => local_int b F u x
  rw [←integral_const_mul,←integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=rough true s t) (r.const_mul 2)
    (ae_of_all _ fun A => mul_nonneg (by norm_num) (mul_nonneg (window_nonneg _ _ _) (w A))))
  refine setIntegral_mono_on (a.const_mul _).integrableOn (r.const_mul _).integrableOn
    (rough_closed _ _ _).measurableSet fun A e => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (rough_cost ht e) (w A)

include h u w in
theorem source_cost (s : Finset (Site b.n)) {t β : ℝ} (ht : 0 ≤ t) (g : 0 ≤ β) :
    β * t^2 * (∫ A in rough true s t, F A ∂linkMeasure b.n) ≤
      4 * s.card * ∫ A, perSite true β A * F A ∂linkMeasure b.n := by
  have z := window_source b F h u s
  have a := mul_le_mul_of_nonneg_left (source_rough b F u w s ht) g
  rw [mul_assoc β]
  refine a.trans_eq ?_
  simp only [perSite,div_mul_eq_mul_div,mul_assoc β,integral_div,integral_const_mul]
  have p : (b.n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  field_simp
  linarith only [congrArg (β * ·) z]

end ExactContacts.FluxShift
