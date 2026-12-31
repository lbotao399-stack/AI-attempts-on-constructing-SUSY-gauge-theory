import TargetReconstruction.Statements.SourceRecursion
/-! # A test of the hypotheses: one label of dimension three, one-dimensional spaces, ratios `16 (s + 1)`.
The free growth: a step multiplies by the ratio, so `G s = 1 / M s`, which is `M s ^ (Δ - 4)`. -/
open Finset
namespace TargetReconstruction.Recursion.Test

noncomputable def A : Schedule Unit where
  Δ _ := 3
  r _ := 0
  L s := 16 * (s + 1)
  k _ := 1
  h _ := 1
  p _ := 1
  K _ := 1
  c₀ := 1

lemma L_pos (s) : 0 < A.L s := by simp only [A]; positivity
lemma M_pos (s) : 0 < A.M s := prod_pos fun _ _ => L_pos _
lemma M_ge (s) : (16:ℝ) ^ s ≤ A.M s := by
  rw [Schedule.M, ← card_range s, ← prod_const, card_range]
  refine prod_le_prod (fun _ _ => by norm_num) fun i _ => ?_
  simp only [A]; push_cast; nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
lemma one_le_M (s) : 1 ≤ A.M s := (one_le_pow₀ (by norm_num)).trans (M_ge s)
lemma e_eq (I : Finset Unit) (h : I.Nonempty) : A.e I = -1 := by
  obtain rfl : I = {()} := by ext ⟨⟩; simpa using h.elim fun x hx => hx
  simp [Schedule.e, A]; norm_num

lemma const_growth (η : ℝ) (h : 0 < η) : ∃ C : ℝ, ∀ s, (1:ℝ) ≤ C * A.M s ^ η :=
  ⟨1, fun s => by rw [one_mul]; exact Real.one_le_rpow (one_le_M s) h.le⟩

theorem admissible : A.Admissible where
  r_mono _ _ _ _ := le_rfl
  one_le_L s := by simp only [A]; nlinarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  one_le_k _ := le_rfl
  one_le_h _ := le_rfl
  one_le_p _ := le_rfl
  k_growth := const_growth
  p_growth := const_growth
  h_growth η h := by simpa [A] using const_growth η h
  L_growth η h := by
    have hl : 0 < Real.log 16 := Real.log_pos (by norm_num)
    refine ⟨16 * (1 / (η * Real.log 16) + 2), fun s => ?_⟩
    have h1 : (16:ℝ) ^ (s * η) ≤ A.M s ^ η := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (M_ge s) h.le
    have h2 : (s:ℝ) * (η * Real.log 16) + 1 ≤ (16:ℝ) ^ (s * η) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      convert Real.add_one_le_exp _ using 2; ring
    have h3 : (s:ℝ) * (η * Real.log 16) ≤ A.M s ^ η := by linarith
    have h4 : (s:ℝ) ≤ 1 / (η * Real.log 16) * A.M s ^ η := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h3
    have h5 : 1 ≤ A.M s ^ η := Real.one_le_rpow (one_le_M s) h.le
    simp only [A] at *; push_cast; nlinarith
  ratio I _ s _ := by
    have h1 : (32:ℝ) ≤ A.L (s + 1) := by
      simp only [A]; push_cast; nlinarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
    have h2 : A.L (s + 1) ^ (-(17 / 20) : ℝ) ≤ 1 / 8 := by
      calc _ ≤ (32:ℝ) ^ (-(17 / 20) : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)
        _ ≤ (32:ℝ) ^ (-(3 / 5) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 8 := by
          rw [show (32:ℝ) = 2 ^ (5:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    simp only [show A.k s = 1 from rfl]; linarith

/-- Multiplication by the ratio, and the inverse. -/
noncomputable def X : Maps.{0} Unit where
  E _ _ := ℝ
  V _ _ := ℝ
  T s _ := AddMonoidHom.mulLeft (A.L (s + 1))
  D _ _ := AddMonoidHom.id ℝ
  S _ _ := AddMonoidHom.id ℝ
  R s _ := AddMonoidHom.mulLeft (A.L (s + 1))⁻¹
  P _ _ _ := 0

theorem bounded (N : ℕ) : X.Bounded A N where
  read_lift _ _ _ _ _ _ := rfl
  step_lift _ _ s _ _ v := mul_inv_cancel_left₀ (L_pos (s + 1)).ne' v
  lift_le _ _ _ _ _ v := (one_mul ‖v‖).ge
  read_le _ _ _ _ _ v := (one_mul ‖v‖).ge
  kernel I _ s _ _ G hG := by
    have h : G = 0 := hG
    rw [h, map_zero, norm_zero, norm_zero, mul_zero]
  inverse_le I hI s _ _ v := by
    have h : ∀ x : ℝ, ‖(A.L (s + 1))⁻¹ * x‖ ≤ 1 * A.L (s + 1) ^ A.e I * ‖x‖ := fun x => by
      rw [e_eq I hI, Real.rpow_neg_one, one_mul, norm_mul, Real.norm_of_nonneg (inv_pos.2 (L_pos _)).le]
    exact h v
  general _ _ _ h := absurd h (Nat.not_lt_zero _)
  product I _ s _ G := by
    rw [show ‖X.P s I G‖ = 0 from norm_zero]
    exact sum_nonneg fun π _ => mul_nonneg (by simp [A]) (prod_nonneg fun _ _ => norm_nonneg _)

/-- A solution at every start `N`, and its coefficient is nowhere zero. -/
noncomputable def solution (N : ℕ) : X.Solution A N fun _ => (1:ℝ) where
  G s _ := ((A.M s)⁻¹ : ℝ)
  Q _ _ := (0:ℝ)
  z _ _ := (0:ℝ)
  v s _ := ((A.M s)⁻¹ : ℝ)
  Q_top _ _ := rfl
  z_eq _ _ s _ _ := (by simp : (0:ℝ) = A.L (s + 1) * 0 + 0)
  Q_eq _ _ s _ _ := (by simp : (0:ℝ) = A.L (s + 1) * 0 + 0 - 0)
  v_start _ _ := (by simp [Schedule.M] : (A.M 0)⁻¹ = 1)
  v_succ _ _ s _ _ := (by simp [Schedule.M, prod_range_succ] :
    (A.M (s + 1))⁻¹ = (A.L (s + 1))⁻¹ * ((A.M s)⁻¹ - 0))
  G_eq _ _ s _ _ := (zero_add _).symm
  G_low _ _ _ h := absurd h (Nat.not_lt_zero _)

/-- All hypotheses of `SourceRecursion` hold together at each depth, and `G` is nonzero. -/
theorem hypotheses_hold : A.Admissible ∧ ∀ N, (∀ I : Finset Unit, I.Nonempty → A.r I ≤ N) ∧
    X.Bounded A N ∧ X.Triangular ∧ ∃ Y : X.Solution A N fun _ => (1:ℝ),
      ∀ s I, Y.G s I ≠ (0:ℝ) :=
  ⟨admissible, fun N => ⟨fun _ _ => N.zero_le, bounded N, fun _ _ _ _ _ => rfl, solution N,
    fun s _ => ne_of_gt (α := ℝ) (inv_pos.2 (M_pos s))⟩⟩

end TargetReconstruction.Recursion.Test
#print axioms TargetReconstruction.Recursion.Test.hypotheses_hold
