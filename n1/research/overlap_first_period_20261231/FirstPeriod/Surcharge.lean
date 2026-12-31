import FirstPeriod.Invisible

/-! A cost on one cutoff per row breaks every uniform scalar shift constant. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

def surcharge (S : Disk fam) (d K : ℕ) (y : ℕ → ℝ) (i N : ℕ) : ℝ :=
  if N = 0 then
    max 0 ((i:ℝ)*S.L i^4 + S.w (y (i-d)) (i-d) K - S.w fam.hi i 0)
  else if i = 1 ∧ 1 < d then (N:ℝ) else 0

theorem surcharge_nonneg (S : Disk fam) (d K : ℕ) (y : ℕ → ℝ) (i N : ℕ) :
    0 ≤ surcharge S d K y i N := by
  unfold surcharge
  split
  · exact le_max_left _ _
  · split <;> positivity

theorem surcharge_kept (S : Disk fam) (d K : ℕ) (y : ℕ → ℝ) (i : ℕ) :
    ∀ᶠ N in atTop, surcharge S d K y (i*d) N = 0 := by
  have h : ¬ (i*d = 1 ∧ 1 < d) := by
    rintro ⟨e, a⟩
    exact (not_le.mpr a) (Nat.le_of_dvd Nat.one_pos (show d ∣ 1 from ⟨i, e.symm.trans (Nat.mul_comm i d)⟩))
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp only [surcharge, hn.ne', if_false, h]

theorem surcharge_six (e : Six S l K C₁) (y : ℕ → ℝ) :
    Six (changeDisk S (surcharge S (l*K) K y)) l K C₁ := by
  refine change_six (surcharge_nonneg _ _ _ _) ?_ (surcharge_kept _ _ _ _) e
  filter_upwards [eventually_gt_atTop 1] with i hi
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp [surcharge, hn.ne', hi.ne']

theorem surcharge_breaks (hK : 0 < K) (hi : fam.lo+C₁ ≤ fam.hi) (y : ℕ → ℝ)
    (hy : ∀ i, y i ∈ Icc (fam.hi-C₁) fam.hi ∧
      (fam.tr fam.hi).β (i+l*K) 0 = (fam.tr (y i)).β i (0+K)) :
    ¬ ScalarShift (changeDisk S (surcharge S (l*K) K y)) l K C₁ := by
  rintro ⟨η,hη⟩
  obtain ⟨i, hiη⟩ := exists_nat_gt (max η 1)
  have hi' : (1:ℝ) < i := (le_max_right _ _).trans_lt hiη
  have hne : i ≠ 1 := (show 1 < i by exact_mod_cast hi').ne'
  have big : η < ((i+l*K : ℕ):ℝ) :=
    ((le_max_left _ _).trans_lt hiη).trans_le (by exact_mod_cast Nat.le_add_right i (l*K))
  have vol : 0 < S.L (i+l*K)^4 := pow_pos (Energy.side_pos fam.lo _) _
  have price := hη i 0 fam.hi ⟨hi, le_rfl⟩ (y i) (hy i).1 (hy i).2
  simp only [changeDisk, surcharge, if_true, Nat.add_sub_cancel, zero_add, hK.ne',
    hne, false_and, if_false, add_zero, Disk.L] at price
  have hlt := mul_lt_mul_of_pos_right big vol
  unfold Disk.L at hlt
  have aux := le_max_right (0:ℝ) (((i+l*K : ℕ):ℝ) * (fam.tr fam.lo).side (i+l*K)^4 +
      S.w (y i) i K - S.w fam.hi (i+l*K) 0)
  linarith only [price, aux, hlt]

end FirstPeriod

#print axioms FirstPeriod.surcharge_nonneg
#print axioms FirstPeriod.surcharge_kept
#print axioms FirstPeriod.surcharge_six
#print axioms FirstPeriod.surcharge_breaks
