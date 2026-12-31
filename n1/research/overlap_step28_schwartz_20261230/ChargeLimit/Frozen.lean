import ChargeLimit.Cancellation

/-! Exact finite decomposition of a shifted profile. Split off the
coefficient at each cell's centre. Both the remaining test and the
difference between adjacent coefficients are of second order. -/
noncomputable section
open Paper Set Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Cells
open Paired Grid

def σ (n : ℕ) := (length n)⁻¹

lemma σ_mem (n : ℕ) : σ n ∈ Icc (0:ℝ) 1 :=
  ⟨inv_nonneg.mpr (length_pos n).le,inv_le_one_of_one_le₀ (length_one n)⟩

lemma σ_norm (n : ℕ) (x : Spatial) : ‖σ n • x‖ = σ n * ‖x‖ := by
  rw [norm_smul,Real.norm_of_nonneg (σ_mem n).1]

lemma σ_apply (n : ℕ) {a : Spatial} (ha : ‖a‖ ≤ 1) : ‖σ n • a‖ ≤ 1 := by
  rw [σ_norm]
  exact mul_le_one₀ (σ_mem n).2 (norm_nonneg _) ha

lemma σ_weight (n : ℕ) (a : Spatial) (C : ℝ) :
    C * σ n * ‖σ n • a‖ = C * (‖a‖ / length n ^ 2) := by
  rw [σ_norm,σ,div_eq_mul_inv,← inv_pow]
  ring

def coeff (h : Profile) (n : ℕ) (a c : Spatial) := diff h (σ n • c) (σ n • a)
def remTest (h : Profile) (n : ℕ) (a c : Spatial) :=
  tr c (err h (σ n • c) (σ n) (σ n • a))

theorem active (h : Profile) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ a : Spatial, ‖a‖ ≤ 1 → ∀ x : Spatial,
      coeff h n a x ≠ 0 → ‖x‖ ≤ B * length n := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport h.factors.b) from h.factors.spaceCompact)
    |>.exists_bound_of_continuousOn (f:=id) continuousOn_id
  have hb (x : Spatial) (hx : h.factors.b x ≠ 0) : ‖x‖ ≤ |B| :=
    (hB x (subset_tsupport _ hx)).trans (le_abs_self _)
  refine ⟨|B|+1,by positivity,?_⟩
  intro n a ha x hx
  rw [← div_le_iff₀ (length_pos n),div_eq_inv_mul]
  change σ n * ‖x‖ ≤ _
  rw [← σ_norm]
  by_cases he : h.factors.b (σ n • x) = 0
  · have hne : h.factors.b (σ n • x - σ n • a) ≠ 0 := by
      intro hz
      exact hx (by simp [coeff,diff,hz,he])
    linarith [hb _ hne,norm_sub_norm_le (σ n • x) (σ n • a),σ_apply n ha]
  · linarith [hb _ he]

theorem diff_profile (h : Profile) (n : ℕ) (a : Spatial) (x : X) :
    (tr a (h n) - h n) x = (↑(h.factors.t (x 3) * coeff h n a (space x)):ℂ) := by
  simp only [sub_apply,tr_apply,h.factors.eqn,PiLp.sub_apply,point_time,sub_zero,
    footprint,map_sub,space_point,smul_sub,coeff,diff,σ,mul_sub,Complex.ofReal_sub]

lemma split_one (h : Profile) (n : ℕ) (a c : Spatial) (x : X) :
    (remTest h n a c + coeff h n a c • tr c (tile h)) x =
      (tr a (h n) - h n) x * (θ (space x - c):ℂ) := by
  have he : σ n • c + σ n • (space x - c) = σ n • space x := by
    rw [← smul_add,add_sub_cancel]
  rw [diff_profile]
  simp only [remTest,add_apply,smul_apply,tr_apply,err_apply,tile_apply,PiLp.sub_apply,
    point_time,sub_zero,map_sub,space_point,delta,he,coeff,Complex.real_smul]
  push_cast
  ring

lemma split_sum (h : Profile) {n N : ℕ} {a : Spatial}
    (hc : ∀ x : Spatial, coeff h n a x ≠ 0 → ‖x‖ ≤ (N:ℝ)-1) :
    tr a (h n) - h n =
      ∑ i ∈ box N, (remTest h n a (center N i) + coeff h n a (center N i) • tr (center N i) (tile h)) := by
  ext x
  rw [sum_apply]
  simp_rw [split_one]
  rw [← Finset.mul_sum,← Complex.ofReal_sum]
  by_cases he : coeff h n a (space x) = 0
  · rw [diff_profile,he,mul_zero,Complex.ofReal_zero,zero_mul]
  · rw [θ_sum _ _ (hc _ he), Complex.ofReal_one,mul_one]

lemma coeff_bound (h : Profile) (d B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ a : Spatial, ‖a‖ ≤ 1 → ∀ c e : Spatial,
    ‖σ n • e‖ ≤ B → ‖c - e‖ ≤ d →
    |coeff h n a c - coeff h n a e| ≤ C * (‖a‖ / length n ^ 2) := by
  obtain ⟨C,hC,hb⟩ := delta_bound h B d
  refine ⟨C,hC,?_⟩
  intro n a ha c e he hc
  have ht := hb _ he _ hc _ (σ_mem n) _ (σ_apply n ha)
  have hd : σ n • e + σ n • (c-e) = σ n • c := by rw [← smul_add,add_sub_cancel]
  rw [delta,hd,σ_weight] at ht
  exact ht

variable {T : QuantumTheory} (P : Paired T) (W : Kinematics T)

theorem rem_bound (ht : Tempered T) (h : Profile) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ a : Spatial, ‖a‖ ≤ 1 → ∀ c : Spatial,
    ‖σ n • c‖ ≤ B → ‖P.Xv W (remTest h n a c)‖ ≤ C * (‖a‖ / length n ^ 2) := by
  obtain ⟨C,hC,t,hb⟩ := P.cost_bound W ht
  obtain ⟨D,hD,he⟩ := err_cost h B t
  refine ⟨C*D,by positivity,?_⟩
  intro n a ha c hc
  rw [remTest,P.shift_norm W]
  refine (hb _).trans ?_
  have hu := he _ hc _ (σ_mem n) _ (σ_apply n ha)
  rw [σ_weight] at hu
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu hC

end ChargeLimit.Physical.Cells
