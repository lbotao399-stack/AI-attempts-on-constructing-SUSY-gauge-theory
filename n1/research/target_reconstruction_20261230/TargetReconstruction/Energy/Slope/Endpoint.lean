import TargetReconstruction.Energy.Slope.Weight

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Endpoint.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 A single uniform endpoint budget, also valid after every real
shift with the stated lower slope. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

variable {l r h t V B : ℝ} {f : ℂ → ℂ} {E : Envelope l r h t V B f}

structure Budget (l r k M : ℝ) (G : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc l r, 0 ≤ G x
  cont : ContinuousOn G (Icc l r)
  bound : ∀ a b, l ≤ a → a ≤ b → b ≤ r → ∀ ξ, Stretch l r k a b ξ →
    (∫ x in a..b, G (ξ x)) ≤ M

def allowance (l r t B k : ℝ) :=
  constantCap t B * (r-l) + polePrice t * (densityCap B * (2 * rayCap k (r-l)))

theorem constant_nonneg (ht : 0 < t) (hb : 0 ≤ B) : 0 ≤ constantCap t B := by
  unfold constantCap
  linarith [regular_nonneg ht hb, density_nonneg hb]

theorem crowd_cont (d : Record E) : ContinuousOn (crowd d) (Icc l r) :=
  (continuousOn_finset_sum _ (fun i _ => weight_cont (no_pole d i))).div_const _

theorem crowd_bound (d : Record E) {k a b : ℝ} {ξ : ℝ → ℝ} (hk : 0 < k)
    (hl : l ≤ a) (hab : a ≤ b) (hr : b ≤ r) (s : Stretch l r k a b ξ) :
    (∫ x in a..b, crowd d (ξ x)) ≤ densityCap B * (2 * rayCap k (r-l)) := by
  have a₀ (i : Fin d.q) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun x => weight (pole d i) (ξ x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (weight_cont (no_pole d i)).comp s.cont s.into
  unfold crowd
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum a₀]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum
    (fun i _ => weight_sum (no_pole d i) hk hl hab hr s)) E.hv.le).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right d.count
    (mul_nonneg (by norm_num) (ray_nonneg hk (sub_nonneg.mpr (hl.trans (hab.trans hr)))))

theorem budget (d : Record E) {k : ℝ} (hk : 0 < k) :
    Budget l r k (allowance l r t B k) (guard d) := by
  have e : 0 ≤ polePrice t := by have := E.ht; unfold polePrice; positivity
  refine ⟨fun x _ => guard_nonneg d x, continuousOn_const.add
    (continuousOn_const.mul (crowd_cont d)), ?_⟩
  intro a b hl hab hr ξ s
  have c : IntervalIntegrable (fun x => crowd d (ξ x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (crowd_cont d).comp s.cont s.into
  unfold guard allowance
  rw [intervalIntegral.integral_add intervalIntegrable_const (c.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b-a)]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (constant_nonneg E.ht E.hb))
    (mul_le_mul_of_nonneg_left (crowd_bound d hk hl hab hr s) e)

end SlopeSelection
