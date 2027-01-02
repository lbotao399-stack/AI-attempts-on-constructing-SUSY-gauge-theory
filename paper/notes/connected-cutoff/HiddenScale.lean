import HiddenPrice
import ScaleSum

/-! The gain from the six touched plaquettes at each of N⁴ hidden links. -/

set_option autoImplicit false
namespace Paper.Occupied
open Paper.ConnectedCutoff Filter
open scoped Topology

private theorem hidden_half_log {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg h₀)
  rw [le_div_iff₀ (by positivity : 0 < x + 2)]
  nlinarith only [h₀, mul_nonneg h₀ (sub_nonneg.mpr h₁)]

theorem hidden_scale (N : ℕ+) {β t : ℝ} (hβ : 0 ≤ β)
    (hs : 48 * β * t ^ 2 ≤ Real.log (N.val : ℝ)) :
    Real.exp ((N.val : ℝ) ^ 3 / 8192) ≤
      (1 + ((1/4 : ℝ) * Real.exp (-8 * β * t ^ 2)) ^ 6) ^ (N.val ^ 4) := by
  let x := ((1/4 : ℝ) * Real.exp (-8 * β * t ^ 2)) ^ 6
  have hn : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.pos
  have hx : x = (1/4096 : ℝ) * Real.exp (-(48 * β * t ^ 2)) := by
    unfold x
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((1/4 : ℝ) ^ 6) = 1/4096 by norm_num,
      show ((6 : ℕ) : ℝ) * (-8 * β * t ^ 2) = -(48 * β * t ^ 2) by push_cast; ring]
  have h₀ : 0 ≤ x := by unfold x; positivity
  have h₁ : x ≤ 1 := by
    rw [hx]
    have he := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (show 0 ≤ 48 * β * t ^ 2 by positivity))
    linarith only [he]
  have hl : (1/4096 : ℝ) * (N.val : ℝ)⁻¹ ≤ x := by
    rw [hx]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.exp_log hn, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hs)
  change Real.exp _ ≤ (1 + x) ^ (N.val ^ 4)
  refine (Real.le_log_iff_exp_le (show 0 < (1 + x) ^ (N.val ^ 4) by positivity)).mp ?_
  rw [Real.log_pow, Nat.cast_pow]
  calc
    _ = (N.val : ℝ) ^ 4 * ((1/4096 : ℝ) * (N.val : ℝ)⁻¹ / 2) := by
      field_simp ; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hl (by norm_num : (0 : ℝ) ≤ 2)).trans
        (hidden_half_log h₀ h₁)) (by positivity)

/-- Use the paper's exact cutoff radius once the inverse coupling grows
at least linearly and the Wilson coefficient grows at most logarithmically
in the side length. -/
theorem hidden_scale_eventually (N : ℕ → ℕ+) (x β : ℕ → ℝ) {c C : ℝ}
    (hc : 0 < c) (hx : ∀ᶠ j : ℕ in atTop, c * (j : ℝ) ≤ x j)
    (hβ : ∀ᶠ j in atTop, 0 ≤ β j ∧ β j ≤ C * Real.log ((N j).val : ℝ)) :
    ∀ᶠ j in atTop, Real.exp (((N j).val : ℝ) ^ 3 / 8192) ≤
      (1 + ((1/4 : ℝ) * Real.exp (-8 * β j * scaleRadius (x j) ^ 2)) ^ 6) ^
        ((N j).val ^ 4) := by
  have h : Tendsto (fun j => 48 * C * scaleRadius (x j) ^ 2) atTop (𝓝 0) := by
    simpa using ((scale_radius_tendsto hc hx).pow 2).const_mul (48 * C)
  filter_upwards [hβ, h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj hs
  change 48 * C * scaleRadius (x j) ^ 2 < 1 at hs
  apply hidden_scale _ hj.1
  calc
    _ ≤ 48 * (C * Real.log ((N j).val : ℝ)) * scaleRadius (x j) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj.2 (by norm_num)) (sq_nonneg _)
    _ = (48 * C * scaleRadius (x j) ^ 2) * Real.log ((N j).val : ℝ) := by ring
    _ ≤ _ := mul_le_of_le_one_left (Real.log_natCast_nonneg _) hs.le

/-- Affine inverse coupling and geometric side lengths. -/
theorem hidden_scale_geometric (M L : ℕ+) (hL : 1 < L.val)
    {x₀ b : ℝ} (h₀ : 0 ≤ x₀) (hb : 0 < b) {β : ℕ → ℝ}
    (hβ : ∀ᶠ j in atTop, 0 ≤ β j ∧ β j ≤ 2 * (x₀ + (j : ℝ) * b)) :
    ∀ᶠ j in atTop, Real.exp (((M * L ^ j).val : ℝ) ^ 3 / 8192) ≤
      (1 + ((1/4 : ℝ) * Real.exp (-8 * β j * scaleRadius (x₀ + (j : ℝ) * b) ^ 2)) ^ 6) ^
        ((M * L ^ j).val ^ 4) := by
  have hlog : 0 < Real.log (L.val : ℝ) := Real.log_pos (by exact_mod_cast hL)
  let C := 2 * (x₀ + b) / Real.log (L.val : ℝ)
  refine hidden_scale_eventually (fun j => M * L ^ j) (fun j => x₀ + (j : ℝ) * b)
    β (C := C) hb ?_ ?_
  · exact Eventually.of_forall fun j => by
      rw [mul_comm b]
      exact le_add_of_nonneg_left h₀
  filter_upwards [hβ, eventually_ge_atTop (1 : ℕ)] with j hj hj'
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj'
  have hm : 0 < (M.val : ℝ) := Nat.cast_pos.mpr M.pos
  have hl : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have hr : Real.log (((M * L ^ j).val) : ℝ) =
      Real.log (M.val : ℝ) + (j : ℝ) * Real.log (L.val : ℝ) := by
    rw [PNat.mul_coe, PNat.pow_coe, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul hm.ne' (pow_ne_zero j hl.ne'), Real.log_pow]
  refine ⟨hj.1, hj.2.trans ?_⟩
  rw [hr]
  calc
    _ ≤ 2 * (x₀ + b) * j := by nlinarith only [mul_le_mul_of_nonneg_left hj₁ h₀]
    _ = C * ((j : ℝ) * Real.log (L.val : ℝ)) := by unfold C; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.log_natCast_nonneg _))
      (by unfold C; positivity)

end Paper.Occupied
