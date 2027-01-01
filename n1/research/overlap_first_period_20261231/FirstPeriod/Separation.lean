import FirstPeriod.Surcharge

/-! Strictness for the family estimates, conditional only on a starting family with the six bounds. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

theorem surcharge_small {d K : ℕ} (hd : 1 < d) (y : ℕ → ℝ)
    (b : Energy.PartitionBound S) :
    ¬ Energy.SmallBoxes (changeDisk S (surcharge S d K y)) d := by
  rintro ⟨A, hA⟩
  obtain ⟨M, bd⟩ := b
  have hlo : fam.lo ∈ fam.I := ⟨le_rfl, fam.lt.le⟩
  have hz : (fam.lo : ℂ) ∈ Metric.ball (0 : ℂ) S.R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg S.lo]
    linarith [S.hi, S.pos, fam.lt]
  obtain ⟨N, hN⟩ := exists_nat_gt (max (M*S.L 1^4+A) 0)
  have hn : N ≠ 0 := (show 0 < N by exact_mod_cast (le_max_right _ _).trans_lt hN).ne'
  have top := (bd 1 N _ hz).2
  have small := hA 1 hd N fam.lo hlo
  rw [← norm_FP (S := changeDisk S (surcharge S d K y)) hlo] at small
  simp only [changeDisk, surcharge, hn, if_false, hd, and_self, if_true, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at small
  have last := small.trans (mul_le_mul_of_nonneg_left top (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp] at last
  linarith only [last, (le_max_left _ _).trans_lt hN]

theorem separated {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W)
    (e : Six S l K C₁) (hK : 0 < K) (hi : fam.lo + C₁ ≤ fam.hi) :
    ∃ (T : Disk fam) (U : ℕ → ℕ → ℂ → ℂ),
      Energy.Formulas T U ∧ T.b = S.b ∧ T.R = S.R ∧
      (∀ i, ∀ᶠ N in atTop, T.F (i*(l*K)) N = S.F (i*(l*K)) N ∧
        T.FP (i*(l*K)) N = S.FP (i*(l*K)) N) ∧
      Six T l K C₁ ∧ ¬ ScalarShift T l K C₁ ∧
      (1 < l*K → ¬ Energy.SmallBoxes T (l*K)) := by
  choose y hy using fun i => e.shift i 0 fam.hi ⟨hi, le_rfl⟩
  let D := surcharge S (l*K) K y
  refine ⟨_, _, change_formulas form D, rfl, rfl, fun i => ?_, surcharge_six e y,
    surcharge_breaks hK hi y hy, fun hd => surcharge_small hd y e.bound⟩
  filter_upwards [surcharge_kept S (l*K) K y i] with N hn
  simp only [changeDisk, D, hn, neg_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul, and_self]

end FirstPeriod

#print axioms FirstPeriod.surcharge_small
#print axioms FirstPeriod.separated
