import JetModes

/-!
# Absolute convergence in the full finite derivative norm

The Fourier series converges for every ordered partial simultaneously.
The identification of the sum uses uniqueness on each continuous entry.
-/
noncomputable section
open UnitAddTorus Finset
namespace E07.Review
variable {p h : ℕ} {C : ℝ} {J : Jet p}

theorem window_absolute (hC : 0 ≤ C) (hd : IsJet (h + (p+1)) J)
    (bound : ∀ a, a.length ≤ h + (p+1) → ‖J a‖ ≤ C) :
    Summable (fun v => ‖mFourierCoeff (J []) v • window h (modeJet v)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
    (summable_tests h hC (fun v => window h (modeJet v)) (window_growth h))
  exact (norm_smul_le (mFourierCoeff (J []) v) (window h (modeJet v))).trans (mul_le_mul_of_nonneg_right (jet_envelope hd bound v)
    (norm_nonneg _))

theorem entry_summable (hC : 0 ≤ C) (hd : IsJet (h + (p+1)) J)
    (bound : ∀ a, a.length ≤ h + (p+1) → ‖J a‖ ≤ C) (i : Slots p h) :
    Summable (mFourierCoeff (J (List.ofFn i.2))) := by
  apply Summable.of_norm_bounded _ (window_absolute hC hd bound)
  intro v
  let a := List.ofFn i.2
  have ha : a.length ≤ h + (p+1) :=
    (show a.length ≤ h by simpa [a] using Nat.le_of_lt_succ i.1.isLt).trans
      (Nat.le_add_right _ _)
  have e := norm_le_pi_norm (mFourierCoeff (J []) v • window h (modeJet v)) i
  refine le_of_eq_of_le ?_ e
  change ‖mFourierCoeff (J a) v‖ =
    ‖mFourierCoeff (J []) v • waveProduct v a • mFourier v‖
  rw [jet_coefficient hd v a ha, mul_comm, ← smul_assoc, smul_eq_mul]
  simpa only [mFourier_norm, mul_one] using
    (norm_smul (mFourierCoeff (J []) v * waveProduct v a) (mFourier v)).symm

theorem window_series (hC : 0 ≤ C) (hd : IsJet (h + (p+1)) J)
    (bound : ∀ a, a.length ≤ h + (p+1) → ‖J a‖ ≤ C) :
    HasSum (fun v => mFourierCoeff (J []) v • window h (modeJet v)) (window h J) := by
  unfold HasSum
  rw [tendsto_pi_nhds]
  intro i
  have t := hasSum_mFourier_series_of_summable (entry_summable hC hd bound i)
  let a := List.ofFn i.2
  have ha : a.length ≤ h + (p+1) :=
    (show a.length ≤ h by simpa [a] using Nat.le_of_lt_succ i.1.isLt).trans
      (Nat.le_add_right _ _)
  have eq (v : Fin p → ℤ) : (mFourierCoeff (J []) v • window h (modeJet v)) i =
      mFourierCoeff (J (List.ofFn i.2)) v • mFourier v := by
    change mFourierCoeff (J []) v • waveProduct v a • mFourier v =
      mFourierCoeff (J a) v • mFourier v
    rw [jet_coefficient hd v a ha, mul_comm, mul_smul]
  simp_rw [Finset.sum_apply, eq]
  exact t

#print axioms E07.Review.window_absolute
#print axioms E07.Review.entry_summable
#print axioms E07.Review.window_series
end E07.Review
