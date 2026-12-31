import TrialShift.Bridge

/-! Uniform bounds on the auxiliary rows. Prices only improve under replacement from a smaller volume. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

variable {a b d : ℕ} {A : ℝ}

theorem live_volume (lat : Lattices F j l)
    (base : ∀ N, usable S d K C a b A 0 N) (i N : ℕ) :
    S.L ((a+(anchor (usable S d K C a b A) K i N).1)*d)^4 ≤
      (completed S d K C a b A).V i := by
  change _ ≤ S.L ((a+i*1)*d)^4
  rw [Nat.mul_one]
  exact volume_mono lat S (Nat.mul_le_mul_right _ (Nat.add_le_add_left (anchor_valid base K i N).1 a))

theorem live_size (lat : Lattices F j l) (size : PartitionSize S)
    (base : ∀ N, usable S d K C a b A 0 N) :
    ∃ B : ℝ, ∀ i N, let Y := completed S d K C a b A
      DifferentiableOn ℂ (Y.F i N) (Metric.ball 0 S.R) ∧
      DifferentiableOn ℂ (Y.FP i N) (Metric.ball 0 S.R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) S.R, ‖Y.F i N z‖ ≤ Real.exp (B*Y.V i) ∧
        ‖Y.FP i N z‖ ≤ Real.exp (B*Y.V i) := by
  obtain ⟨M, hM⟩ := size
  refine ⟨|M|, fun i N => ?_⟩
  let u := anchor (usable S d K C a b A) K i N
  obtain ⟨p,q,r⟩ := hM ((a+u.1)*d) (b+u.2)
  simp only [completed,rows,lane,readRow,Nat.mul_one]
  refine ⟨p, q, fun z hz => ?_⟩
  have c := live_volume lat base i N
  change _ ≤ S.L ((a+i*1)*d)^4 at c
  rw [Nat.mul_one] at c
  have t := Real.exp_le_exp.mpr (mul_le_mul (le_abs_self M) c (by positivity) (abs_nonneg _))
  exact ⟨(r _ hz).1.trans t,(r _ hz).2.trans t⟩

theorem live_price (lat : Lattices F j l) (pa : 0 ≤ A)
    (base : ∀ N, usable S d K C a b A 0 N) (i N : ℕ) :
    ∃ y ∈ F.I, let Y := completed S d K C a b A
      Real.exp (-(A*Y.V i)) ≤ ‖Y.FP i N y‖ ∧ Real.exp (-(A*Y.V i)) ≤ ‖Y.F i N y‖ := by
  obtain ⟨x,hx,hp,hq⟩ := (anchor_valid base K i N).2.1
  have t := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (live_volume lat base i N) pa))
  refine ⟨x,hx,?_⟩
  simp only [completed, rows, readRow, lane, Nat.mul_one] at t ⊢
  exact ⟨t.trans hp,t.trans hq⟩

end TrialShift

#print axioms TrialShift.live_volume
#print axioms TrialShift.live_size
#print axioms TrialShift.live_price
