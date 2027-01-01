import FirstPeriod.Rows
import FirstPeriod.Prices
import SlopeSelection.Seven

/-! The real anchor has no larger volume than its row. Upper and lower prices use different signs. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

theorem volume_mono (lat : Lattices fam j l) (S : Disk fam) {i n : ℕ} (h : i ≤ n) :
    S.L i ^ 4 ≤ S.L n ^ 4 := by
  rw [volume_pow lat, volume_pow lat]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h) _

theorem bounded_rows (lat : Lattices fam j l) (size : PartitionSize S)
    {A : ℝ} (base : ∀ N, Priced S (l*K) A 0 N) :
    ∃ B : ℝ, ∀ i N,
      let Y := rows (S.model (l*K) K C₁) (Priced S (l*K) A)
      DifferentiableOn ℂ (Y.F i N) (Metric.ball 0 S.R) ∧
      DifferentiableOn ℂ (Y.FP i N) (Metric.ball 0 S.R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) S.R, ‖Y.F i N z‖ ≤ Real.exp (B*Y.V i) ∧
        ‖Y.FP i N z‖ ≤ Real.exp (B*Y.V i) := by
  obtain ⟨M, hM⟩ := size
  refine ⟨|M|, fun i N => ?_⟩
  let u := anchor (Priced S (l*K) A) K i N
  have hle : u.1 ≤ i := (anchor_valid base K i N).1
  obtain ⟨ha,hb,h⟩ := hM (u.1*(l*K)) u.2
  refine ⟨ha, hb, fun z hz => ?_⟩
  have cost : Real.exp (M*S.L (u.1*(l*K))^4) ≤ Real.exp (|M| * S.L (i*(l*K))^4) :=
    Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _)
      (volume_mono lat S (Nat.mul_le_mul_right _ hle)) (by positivity) (abs_nonneg _))
  exact ⟨(h z hz).1.trans cost, (h z hz).2.trans cost⟩

theorem high_rows (lat : Lattices fam j l) {A : ℝ} (pa : 0 ≤ A)
    (base : ∀ N, Priced S (l*K) A 0 N) (i N : ℕ) :
    ∃ y ∈ fam.I,
      let Y := rows (S.model (l*K) K C₁) (Priced S (l*K) A)
      Real.exp (-(A*Y.V i)) ≤ ‖Y.FP i N y‖ ∧ Real.exp (-(A*Y.V i)) ≤ ‖Y.F i N y‖ := by
  obtain ⟨le, y, hy, p, a⟩ := anchor_valid base K i N
  have cost := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (volume_mono lat S (Nat.mul_le_mul_right (l*K) le)) pa))
  exact ⟨y, hy, cost.trans p, cost.trans a⟩

end FirstPeriod

#print axioms FirstPeriod.volume_mono
#print axioms FirstPeriod.bounded_rows
#print axioms FirstPeriod.high_rows
