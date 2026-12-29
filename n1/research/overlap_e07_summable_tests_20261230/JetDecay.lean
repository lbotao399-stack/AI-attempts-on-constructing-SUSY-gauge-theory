import TorusPartial
import SharpTests

/-!
# Coefficient decay proved from coordinate derivatives

Entries of a jet are indexed by lists of coordinate derivatives.
Only entries through the stated order and their derivative relations
are required. No summability or coefficient estimate is assumed.
-/
noncomputable section
open UnitAddTorus Finset
namespace E07.Review
variable {p : ℕ}

abbrev Jet (p : ℕ) := List (Fin p) → C(UnitAddTorus (Fin p), ℂ)

def IsJet (m : ℕ) (J : Jet p) : Prop :=
  ∀ (a : List (Fin p)), a.length < m → ∀ j : Fin p, IsPartial j (J a) (J (j :: a))

theorem coefficient_power {m : ℕ} {J : Jet p} (hd : IsJet m J)
    (v : Fin p → ℤ) (j : Fin p) (n : ℕ) (hn : n ≤ m) :
    mFourierCoeff (J (List.replicate n j)) v =
      waveNumber (v j) ^ n * mFourierCoeff (J []) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, coefficient_partial j _ _ (hd _ (by simpa using hn) j),
      ih (by omega), pow_succ', mul_assoc]

theorem waveNumber_norm (k : ℤ) :
    ‖waveNumber k‖ = (2 * Real.pi) * k.natAbs := by
  rw [waveNumber, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Int.cast_natAbs, Int.cast_abs]
  simp

theorem jet_decay {m : ℕ} {J : Jet p} {C : ℝ} (hd : IsJet m J)
    (bound : ∀ a, a.length ≤ m → ‖J a‖ ≤ C) (v : Fin p → ℤ) :
    ‖mFourierCoeff (J []) v‖ ≤ C / ((freq v : ℝ) + 1)^m := by
  by_cases hv : freq v = 0
  · simpa [hv] using (coefficient_le (J []) v).trans (bound [] (Nat.zero_le m))
  have nonempty : (univ : Finset (Fin p)).Nonempty := by
    by_contra h
    exact hv (by simp [freq, not_nonempty_iff_eq_empty.mp h])
  obtain ⟨j,_,hj⟩ := univ.exists_mem_eq_sup nonempty (fun i => (v i).natAbs)
  have lower : (1 : ℝ) ≤ freq v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv
  have w : (freq v : ℝ) + 1 ≤ ‖waveNumber (v j)‖ := by
    change freq v = _ at hj
    rw [waveNumber_norm, ← hj]
    nlinarith [Real.two_le_pi]
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) w m)
    (norm_nonneg _)).trans ?_
  rw [← norm_pow, ← norm_mul, ← coefficient_power hd v j m le_rfl]
  exact (coefficient_le _ _).trans (bound _ (by simp))

theorem jet_envelope {h : ℕ} {J : Jet p} {C : ℝ} (hd : IsJet (h + (p+1)) J)
    (bound : ∀ a, a.length ≤ h + (p+1) → ‖J a‖ ≤ C) (v : Fin p → ℤ) :
    ‖mFourierCoeff (J []) v‖ ≤ envelope h C v :=
  jet_decay hd bound v

#print axioms E07.Review.Jet
#print axioms E07.Review.IsJet
#print axioms E07.Review.coefficient_power
#print axioms E07.Review.waveNumber_norm
#print axioms E07.Review.jet_decay
#print axioms E07.Review.jet_envelope
end E07.Review
