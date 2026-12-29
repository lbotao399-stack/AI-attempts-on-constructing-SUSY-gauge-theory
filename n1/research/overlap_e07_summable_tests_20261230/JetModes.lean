import JetDecay

/-!
# The finite jet norm of a character and its Fourier coefficients
-/
noncomputable section
open UnitAddTorus Finset
namespace E07.Review
variable {p : ℕ}

def waveProduct (v : Fin p → ℤ) : List (Fin p) → ℂ
  | [] => 1
  | j :: a => waveNumber (v j) * waveProduct v a

def modeJet (v : Fin p → ℤ) : Jet p := fun a => waveProduct v a • mFourier v

theorem mode_isJet (m : ℕ) (v : Fin p → ℤ) : IsJet m (modeJet v) := by
  intro a _ j x t
  change HasDerivAt (fun t : ℝ => waveProduct v a * mFourier v (x + axis j t))
    ((waveNumber (v j) * waveProduct v a) * mFourier v (x + axis j t)) t
  rw [mul_comm (waveNumber (v j)) (waveProduct v a), mul_assoc]
  exact (mode_translated_deriv v j x t).const_mul _

theorem jet_coefficient {m : ℕ} {J : Jet p} (hd : IsJet m J)
    (v : Fin p → ℤ) (a : List (Fin p)) (ha : a.length ≤ m) :
    mFourierCoeff (J a) v = waveProduct v a * mFourierCoeff (J []) v := by
  induction a with
  | nil => simp [waveProduct]
  | cons j a ih =>
    have lt : a.length < m := by simpa using ha
    rw [coefficient_partial _ _ _ (hd _ lt j), ih lt.le, waveProduct, mul_assoc]

/-- All ordered coordinate partials through order h, with the sup norm. -/
abbrev Slots (p h : ℕ) := Σ n : Fin (h+1), Fin n.val → Fin p
abbrev Window (p h : ℕ) := Slots p h → C(UnitAddTorus (Fin p), ℂ)

def window (h : ℕ) (J : Jet p) : Window p h := fun a => J (List.ofFn a.2)

theorem waveProduct_le (v : Fin p → ℤ) (a : List (Fin p)) :
    ‖waveProduct v a‖ ≤ (2 * Real.pi * ((freq v : ℝ) + 1))^a.length := by
  induction a with
  | nil => simp [waveProduct]
  | cons j a ih =>
    have h : ((v j).natAbs : ℝ) ≤ freq v := by
      exact_mod_cast (le_sup (f := fun i => (v i).natAbs) (mem_univ j))
    rw [waveProduct, norm_mul, List.length_cons, pow_succ', waveNumber_norm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      ih (norm_nonneg _) (by positivity)

theorem window_growth (h : ℕ) (v : Fin p → ℤ) :
    ‖window h (modeJet v)‖ ≤ (2 * Real.pi)^h * ((freq v : ℝ) + 1)^h := by
  rw [← mul_pow, pi_norm_le_iff_of_nonneg (by positivity)]
  intro a
  let w := List.ofFn a.2
  have le : w.length ≤ h := by simpa [w] using Nat.le_of_lt_succ a.1.isLt
  have h₀ : 1 ≤ 2 * Real.pi * ((freq v : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi])
      (by exact le_add_of_nonneg_left (by positivity))
  change ‖waveProduct v w • mFourier v‖ ≤ _
  refine (norm_smul_le (waveProduct v w) (mFourier v)).trans ?_
  rw [mFourier_norm, mul_one]
  exact (waveProduct_le v w).trans (pow_le_pow_right₀ h₀ le)

#print axioms E07.Review.waveProduct
#print axioms E07.Review.modeJet
#print axioms E07.Review.mode_isJet
#print axioms E07.Review.jet_coefficient
#print axioms E07.Review.Slots
#print axioms E07.Review.Window
#print axioms E07.Review.window
#print axioms E07.Review.waveProduct_le
#print axioms E07.Review.window_growth
end E07.Review
