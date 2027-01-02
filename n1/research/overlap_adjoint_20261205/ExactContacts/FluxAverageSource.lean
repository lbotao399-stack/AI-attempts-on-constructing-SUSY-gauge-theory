import ExactContacts.FluxRough
import ExactContacts.FluxSpread

/-! # A local action on the translated source with its actual normalization -/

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
  (h : ∀ d A, F (move d A) = F A) (u : Continuous F)

include h in
theorem local_source (x y : Site b.n) :
    (∫ A, localDeficit true y A * F A ∂linkMeasure b.n) =
      ∫ A, localDeficit true x A * F A ∂linkMeasure b.n := by
  let d : Fin 4 → ℤ := fun i => (coord (y-x) i).val
  have t : shiftSite d x = y := by
    change (Fluctuation.shift (y-x)).site x = _
    rw [Fluctuation.shift_site,add_sub_cancel]
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,←integral_complex_ofReal,
    ← integral_move d (fun A => ((localDeficit true x A * F A : ℝ) : ℂ))]
  simp only [h,local_move,t]

include u in
theorem local_int (x : Site b.n) :
    Integrable (fun A => localDeficit true x A * F A) (linkMeasure b.n) :=
  ((local_continuous _ _).mul u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include h u in
theorem window_source (s : Finset (Site b.n)) :
    (b.n:ℝ)^4 * (∫ A, window true s A * F A ∂linkMeasure b.n) =
      s.card * ∫ A, deficit true A * F A ∂linkMeasure b.n := by
  simp only [window,← local_sum,Finset.sum_mul]
  rw [integral_finset_sum _ fun x _ => local_int b F u x,
    integral_finset_sum _ fun x _ => local_int b F u x]
  simp only [local_source b F h 0,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Site b.n) = b.n^4 by simp [Site]; ring,Nat.cast_pow]
  ring

end ExactContacts.FluxShift
