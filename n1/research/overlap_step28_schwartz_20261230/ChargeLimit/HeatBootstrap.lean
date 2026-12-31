import ChargeLimit.HeatControl

/-! Removing a spatial smearing radius by comparison at half the heat.
If the two-sided smearing bound has exponents N and J, the point bound
has order N+J. Only finitely many steps are needed at each radius. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat

variable {e r s C : ℝ} {N J : ℕ}

def Scale (r : ℝ) : Prop := 0 < r ∧ r ≤ 1

lemma Scale.half (h : Scale e) : Scale (e/2) :=
  ⟨half_pos h.1,(half_le_self h.1.le).trans h.2⟩

lemma Scale.mul (he : Scale e) (hr : Scale r) : Scale (e*r) :=
  ⟨mul_pos he.1 hr.1,mul_le_one₀ he.2 hr.1.le hr.2⟩

def ratio (q : ℕ) : ℝ := (16*2^q)⁻¹

lemma ratio_scale (q : ℕ) : Scale (ratio q) := by
  have hp : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  unfold ratio
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩

def cost (N J : ℕ) (C : ℝ) := C * 2^N * (ratio (N+J))⁻¹ ^ J

lemma cost_large (h : 0 ≤ C) (N J : ℕ) : C ≤ cost N J C := by
  have hp := (ratio_scale (N+J)).1
  have hi := (ratio_scale (N+J)).2
  unfold cost
  exact (le_mul_of_one_le_right h (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=N))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ((one_le_inv₀ hp).mpr hi)))

lemma cost_eq (N J : ℕ) (C e : ℝ) :
    C * (e/2)⁻¹ ^ N * (ratio (N+J) * e)⁻¹ ^ J =
      cost N J C * e⁻¹ ^ (N+J) := by
  rw [cost,inv_div,div_eq_mul_inv,mul_pow,mul_inv,mul_pow,pow_add]
  ring

lemma absorb (q : ℕ) (A : ℝ) (he : 0 < e) :
    (8 * (ratio q * e) / e) * (2 * A * (e/2)⁻¹ ^ q) = A * e⁻¹ ^ q := by
  rw [ratio,inv_div,div_eq_mul_inv (2:ℝ) e,mul_pow]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] {B : ℝ → ℝ → E}

structure SmearEstimate (B : ℝ → ℝ → E) (N J : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  raw : ∀ e r, Scale e → Scale r → ‖B e r‖ ≤ C * e⁻¹ ^ N * r⁻¹ ^ J
  step : ∀ e r s, Scale e → Scale r → Scale s →
    ‖B e r‖ ≤ ‖B (e/2) s‖ + 8*s/e * ‖B (e/2) r‖
  compare : ∀ e r s, Scale e → Scale r → Scale s →
    dist (B e r) (B e s) ≤ 8*s/e * ‖B (e/2) r‖ + 8*r/e * ‖B (e/2) s‖

theorem SmearEstimate.uniform (h : SmearEstimate B N J C) (he : Scale e) (hr : Scale r) :
    ‖B e r‖ ≤ 2 * cost N J C * e⁻¹ ^ (N+J) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (e/r) (by norm_num : (1:ℝ) < 2)
  have hh : e ≤ 2^n*r := ((div_lt_iff₀ hr.1).mp hn).le
  clear hn
  induction n generalizing e with
  | zero =>
    rw [pow_zero,one_mul] at hh
    have hc := h.nonneg.trans (cost_large h.nonneg N J)
    have ht := he.1
    have hu := hr.1
    refine (h.raw e r he hr).trans ?_
    rw [pow_add,← mul_assoc]
    have hd : C ≤ 2 * cost N J C := (cost_large h.nonneg N J).trans (by linarith)
    gcongr
  | succ n ih =>
    rw [pow_succ] at hh
    have hb := ih he.half (by linarith)
    let s := ratio (N+J)*e
    have hs : Scale s := (ratio_scale _).mul he
    have ht := he.1
    have hu := hs.1
    refine (h.step e r s he hr hs).trans ((add_le_add (h.raw _ _ he.half hs)
      (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_)
    unfold s
    rw [cost_eq,absorb _ _ he.1]
    ring

end ChargeLimit.Heat
