import ChargeLimit.Grid
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An infrared estimate in three spatial dimensions from graded locality.
For x = CΩ and y = C†Ω the two off-diagonal Gram entries cancel. Neither
family of translates need be orthogonal separately. No spectral resolution,
operator bound on C, vacuum clustering or uniform norm bound on v is used.
-/
noncomputable section
open Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit

abbrev Corners := Fin 3 → Bool

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Only spatial translation composition and isometry are used. -/
structure Shifts (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : Spatial → H ≃ₗᵢ[ℂ] H
  add : ∀ a b x, U (a + b) x = U a (U b x)

namespace Shifts
variable (T : Shifts H)

/-- The two terms are the vacuum matrix elements of a spacelike
anticommutator. Note the reversed order in the second term. -/
def Separated (d : ℝ) (x y : H) : Prop :=
  ∀ a b : Spatial, d ≤ ‖a - b‖ →
    ⟪T.U a x, T.U b x⟫_ℂ + ⟪T.U b y, T.U a y⟫_ℂ = 0

/-- Translation modulus of a single vector, with the spatial sup norm. -/
def Modulus (v : H) (K : ℝ) : Prop :=
  ∀ a : Spatial, ‖T.U a v - v‖ ≤ K * ‖a‖

def corner (d : ℝ) (i : Corners) : Spatial := fun k => if i k then d else 0

theorem corners_card : Fintype.card Corners = 8 := by
  simp [Corners]

theorem corner_le {d : ℝ} (hd : 0 ≤ d) (i : Corners) : ‖corner d i‖ ≤ d := by
  rw [pi_norm_le_iff_of_nonneg hd]
  intro k
  simp only [corner, Real.norm_eq_abs]
  split <;> simp [abs_of_nonneg hd, hd]

theorem corner_sub_le {d : ℝ} (hd : 0 ≤ d) (i j : Corners) :
    ‖corner d i - corner d j‖ ≤ d := by
  rw [pi_norm_le_iff_of_nonneg hd]
  intro k
  simp only [Pi.sub_apply, corner, Real.norm_eq_abs]
  split_ifs <;> simp [abs_of_nonneg hd, hd]

theorem corner_sub_ge (d : ℝ) {i j : Corners} (h : i ≠ j) :
    d ≤ ‖corner d i - corner d j‖ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (norm_le_pi_norm (corner d i - corner d j) k)
  simp only [Pi.sub_apply, corner, Real.norm_eq_abs]
  cases hi : i k <;> cases hj : j k <;> simp [hi,hj] at hk ⊢
  all_goals exact le_abs_self _

/-- Unnormalised sum over the eight corners of a spatial cube. -/
def block (d : ℝ) (x : H) : H := ∑ i : Corners, T.U (corner d i) x

private theorem block_inner (d : ℝ) (x y : H) (a b : Spatial) :
    ⟪T.U a (T.block d x), T.U b (T.block d y)⟫_ℂ =
      ∑ i : Corners, ∑ j : Corners,
        ⟪T.U (a + corner d i) x, T.U (b + corner d j) y⟫_ℂ := by
  simp only [block, map_sum, sum_inner]
  simp only [inner_sum, T.add]

/-- The new separation scale is twice the old one. -/
theorem block_separated {d : ℝ} (hd : 0 ≤ d) {x y : H} (h : T.Separated d x y) :
    T.Separated (2*d) (T.block d x) (T.block d y) := by
  intro a b hab
  rw [block_inner, block_inner, Finset.sum_comm (f := fun i j =>
    ⟪T.U (b + corner d i) y, T.U (a + corner d j) y⟫_ℂ), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  apply h
  have he : a - b = (a + corner d i - (b + corner d j)) - (corner d i - corner d j) := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have ht := norm_sub_le (a + corner d i - (b + corner d j)) (corner d i - corner d j)
  rw [← he] at ht
  linarith [corner_sub_le hd i j]

/-- Exact sum of both Gram diagonals. In particular the mean has norm at
most 1/√8 times the original combined norm. -/
theorem block_energy {d : ℝ} {x y : H} (h : T.Separated d x y) :
    ‖T.block d x‖^2 + ‖T.block d y‖^2 = 8 * (‖x‖^2 + ‖y‖^2) := by
  have hc : ⟪T.block d x, T.block d x⟫_ℂ + ⟪T.block d y, T.block d y⟫_ℂ =
      8 * (⟪x,x⟫_ℂ + ⟪y,y⟫_ℂ) := by
    simp only [block, sum_inner]
    simp only [inner_sum]
    rw [Finset.sum_comm (f := fun i j =>
      ⟪T.U (corner d i) y, T.U (corner d j) y⟫_ℂ), ← Finset.sum_add_distrib]
    have he (i : Corners) : (∑ j : Corners,
        (⟪T.U (corner d i) x, T.U (corner d j) x⟫_ℂ +
         ⟪T.U (corner d j) y, T.U (corner d i) y⟫_ℂ)) = ⟪x,x⟫_ℂ + ⟪y,y⟫_ℂ := by
      rw [Finset.sum_eq_single i]
      · rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
      · intro j _ hj
        exact h _ _ (corner_sub_ge d (Ne.symm hj))
      · simp
    simp_rw [← Finset.sum_add_distrib, he]
    simp [mul_add]
  simp only [inner_self_eq_norm_sq_to_K] at hc
  apply Complex.ofReal_injective
  push_cast
  exact hc

private theorem block_error {d K M : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K)
    {x v : H} (hx : ‖x‖ ≤ M) (hv : T.Modulus v K) :
    ‖8 * ⟪x,v⟫_ℂ - ⟪T.block d x,v⟫_ℂ‖ ≤ 8 * (M * (K * d)) := by
  have he : 8 * ⟪x,v⟫_ℂ = ∑ i : Corners, ⟪T.U (corner d i) x, T.U (corner d i) v⟫_ℂ := by
    simp
  rw [he, block, sum_inner, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Corners, M * (K * d) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← inner_sub_right]
      refine (norm_inner_le_norm ..).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul hx ((hv _).trans (mul_le_mul_of_nonneg_left (corner_le hd i) hK))
        (norm_nonneg _) ((norm_nonneg x).trans hx)
    _ = _ := by simp

/-- The ratio 3/8 bounds 1/√8. The spatial scale grows by 2, so the
errors sum with ratio at most 3/4, including the first scale. -/
theorem finite_estimate {K : ℝ} (hK : 0 ≤ K) {v : H} (hv : T.Modulus v K) (n : ℕ)
    {d M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) {x y : H} (h : T.Separated d x y)
    (hxy : ‖x‖^2 + ‖y‖^2 ≤ M^2) :
    ‖⟪x,v⟫_ℂ‖ ≤ M * (4*d*K + (3/8:ℝ)^n * ‖v‖) := by
  induction n generalizing d M x y with
  | zero =>
    have hx : ‖x‖ ≤ M := by nlinarith [sq_nonneg ‖y‖]
    rw [pow_zero, one_mul]
    exact (norm_inner_le_norm ..).trans (mul_le_mul hx
      (le_add_of_nonneg_left (by positivity)) (norm_nonneg _) hM)
  | succ n ih =>
    have hx : ‖x‖ ≤ M := by nlinarith [sq_nonneg ‖y‖]
    have hb := ih (d := 2*d) (M := 3*M) (by positivity) (by positivity)
      (T.block_separated hd h) (by rw [T.block_energy h]; nlinarith [sq_nonneg M])
    have ht := norm_sub_norm_le (8 * ⟪x,v⟫_ℂ) ⟪T.block d x,v⟫_ℂ
    rw [norm_mul, show ‖(8:ℂ)‖ = (8:ℝ) by norm_num] at ht
    have he := T.block_error hd hK hx hv
    rw [pow_succ]
    linarith

/-- Equal-time infrared estimate. The right side has no factor ‖v‖.
In particular it remains useful for localized charges of divergent norm. -/
theorem spatial_estimate {d M K : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {x y v : H} (h : T.Separated d x y) (hxy : ‖x‖^2 + ‖y‖^2 ≤ M^2)
    (hv : T.Modulus v K) : ‖⟪x,v⟫_ℂ‖ ≤ M * (4*d*K) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/8:ℝ)) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => M * (4*d*K + (3/8:ℝ)^n * ‖v‖)) atTop (𝓝 (M*(4*d*K))) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      ((tendsto_const_nhds (x := 4*d*K)).add (ht.mul_const ‖v‖))
  exact ge_of_tendsto' hlim fun n => T.finite_estimate hK hv n hd hM h hxy

/-- A local Lipschitz estimate for translations suffices. Dividing
large displacements avoids ever enlarging the spatial grid with the shift. -/
theorem modulus_of_unit {v : H} {K : ℝ}
    (h : ∀ a : Spatial, ‖a‖ ≤ 1 → ‖T.U a v - v‖ ≤ K * ‖a‖) :
    T.Modulus v K := by
  intro a
  obtain ⟨m,hm⟩ := exists_nat_gt ‖a‖
  have hm' : 0 < (m:ℝ) := (norm_nonneg _).trans_lt hm
  let b := (m:ℝ)⁻¹ • a
  have hb : ‖b‖ ≤ 1 := by
    unfold b
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hm'.le,
      ← div_eq_inv_mul,div_le_one hm']
    exact hm.le
  have hu : T.U 0 v = v := (T.U 0).injective (by rw [← T.add,zero_add])
  have hc (n : ℕ) : ‖T.U (n • b) v - v‖ ≤ n * (K * ‖b‖) := by
    induction n with
    | zero => simp [hu]
    | succ n ih =>
      rw [succ_nsmul,T.add]
      calc
        _ ≤ ‖T.U (n • b) (T.U b v) - T.U (n • b) v‖ + ‖T.U (n • b) v - v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K * ‖b‖ + n * (K * ‖b‖) := by
          rw [← map_sub,LinearIsometryEquiv.norm_map]
          exact add_le_add (h b hb) ih
        _ = _ := by push_cast; ring
  have he : m • b = a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ hm'.ne' a
  have hnorm : (m:ℝ) * ‖b‖ = ‖a‖ := by
    have hh := congrArg norm he
    rwa [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg hm'.le] at hh
  have hh := hc m
  rw [he,mul_left_comm,hnorm] at hh
  exact hh

end Shifts
end ChargeLimit
