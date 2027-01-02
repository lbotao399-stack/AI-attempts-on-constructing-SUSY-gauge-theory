import ExactContacts.FluxFloor
import ExactContacts.FluxSourceBound

/-! # One upper bound for the mean deficit per site under every small-radius spectral source -/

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

theorem spread_first (b : Geometry) {β c : ℝ} (r : ℝ) (p : 0 < c)
    (g : 0 ≤ β) (k : β ≤ (b.n:ℝ)^2)
    (l : Curvature.scale b.n β * c^(b.n^4) ≤ spread b.n β r) :
    (∫ A, perSite true β A * Marked.spreadDensity β r A ∂linkMeasure b.n) ≤
      2 * max 1 (2*upperCost/c) * spread b.n β r := by
  have t := spread_continuous b β r
  have a := spread_nonneg b β r
  refine le_trans ?_ (paid_moment true t a p (by norm_num : (1:ℝ) ≤ 2) g k ?_ l)
  · apply integral_mono_of_nonneg (.of_forall fun A =>
      mul_nonneg (perSite_nonneg _ g _) (a A)) (exp_perSite_int _ _ t)
    exact .of_forall fun A => mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (a A)
  intro A
  refine (spread_sector b β A r).trans ?_
  exact mul_le_mul (le_self_pow₀ (by norm_num) (pow_ne_zero _ (NeZero.ne b.n)))
    (sector_bare β A) (sector_nonneg b β A) (by positivity)

theorem spread_rough (b : Geometry) {β c : ℝ} (r : ℝ) (p : 0 < c)
    (k : β ≤ (b.n:ℝ)^2)
    (l : Curvature.scale b.n β * c^(b.n^4) ≤ spread b.n β r)
    (s : Finset (Site b.n)) {t : ℝ} (v : 0 < t) (a : 0 < β) :
    (∫ A in rough true s t, Marked.spreadDensity β r A ∂linkMeasure b.n) ≤
      (8 * max 1 (2*upperCost/c)) * (s.card / (β*t^2)) * spread b.n β r := by
  have m := (source_cost b (Marked.spreadDensity β r)
    (fun d => spread_move b d β r) (spread_continuous b _ _)
    (spread_nonneg b _ _) s v.le a.le).trans
      (mul_le_mul_of_nonneg_left (spread_first b r p a.le k l) (by positivity))
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact m.trans_eq (by ring)

end ExactContacts.FluxShift
