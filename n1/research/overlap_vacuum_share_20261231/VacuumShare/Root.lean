import VacuumShare.Balance

/-! A positive limit of the first product at bounded volume recovers the original A value and a strictly positive complementary share. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

theorem recover_root {a p : ℕ → ℝ} {H U V r : ℝ} (v : 0 < V)
    (ha : ∀ n, 0 < a n) (hp : ∀ n, 0 ≤ p n)
    (cap : ∀ n, a n + p n ≤ Real.exp (U*V))
    (h : Tendsto (fun n => a n * (a n + p n)) atTop (𝓝 (Real.exp (-(V*H)))))
    (t : Tendsto (fun n => damp (p n / a n)) atTop (𝓝 r)) :
    0 < 1-r ∧ ∃ B ≤ H + U, Tendsto a atTop (𝓝 (Real.exp (-(V*B)))) := by
  let y := Real.exp (-(V*H))
  let z := Real.sqrt (y * (1-r))
  have hz : Tendsto a atTop (𝓝 z) := by
    apply (h.mul (tendsto_const_nhds.sub t)).sqrt.congr
    intro n
    simp only [show 1 - damp (p n/a n) = _ from (scalar_ratio (ha n) (hp n)).2]
    have w := add_pos_of_pos_of_nonneg (ha n) (hp n)
    rw [show a n * (a n + p n) * (a n / (a n + p n)) = (a n)^2 by field_simp; ring,
      Real.sqrt_sq (ha n).le]
  have u : y ≤ z * Real.exp (U*V) :=
    le_of_tendsto_of_tendsto' h (hz.mul_const _) fun n =>
      mul_le_mul_of_nonneg_left (cap n) (ha n).le
  have yp : 0 < y := Real.exp_pos _
  have zp : 0 < z := pos_of_mul_pos_left (yp.trans_le u) (Real.exp_pos _).le
  have q : 0 < 1-r := pos_of_mul_pos_right (Real.sqrt_pos.mp zp) yp.le
  let B := -Real.log z / V
  have eq : Real.exp (-(V*B)) = z := by
    rw [show -(V*B) = Real.log z by unfold B; field_simp, Real.exp_log zp]
  refine ⟨q,B,?_,by rwa [eq]⟩
  apply le_of_mul_le_mul_left _ v
  unfold y at u
  rw [← eq, ← Real.exp_add, Real.exp_le_exp] at u
  linarith

end VacuumShare

#print axioms VacuumShare.recover_root
