import TargetReconstruction.Periodic.Nodes

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Energy

open Function
/-- A smooth function with compact support as a test function. -/
def ofCompact (u : Space → ℂ) (h1 : ContDiff ℝ ∞ u) (h2 : HasCompactSupport u) : Test where
  toFun := u
  smooth' := h1
  decay' k n := by
    have hc : Continuous fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n u x‖ :=
      (continuous_norm.pow k).mul (h1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have hs : HasCompactSupport fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n u x‖ := (h2.iteratedFDeriv n).norm.mul_left
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

/-! ### One direction -/

def hat (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

theorem hat_zero {t : ℝ} (h : 1 ≤ |t|) : hat t = 0 := by
  unfold hat
  rcases le_abs'.1 h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le h, sub_self]

theorem contDiff_hat : ContDiff ℝ ∞ hat :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub Real.smoothTransition.contDiff

theorem hat_sum {t : ℝ} {M : ℕ} (h : |t| ≤ M) : ∑ i ∈ Finset.range (2 * M + 1), hat (t - ((i : ℝ) - M)) = 1 := by
  have h1 := abs_le.1 h
  have e : ∀ i : ℕ, hat (t - ((i : ℝ) - M)) = Real.smoothTransition (t + M + 1 - (i : ℕ)) - Real.smoothTransition (t + M + 1 - ((i + 1 : ℕ) : ℝ)) := fun i => by
    unfold hat; congr 2 <;> push_cast <;> ring
  simp only [e]
  rw [Finset.sum_range_sub' fun i : ℕ => Real.smoothTransition (t + M + 1 - (i : ℕ))]
  rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith), Real.smoothTransition.zero_of_nonpos (by push_cast; linarith), sub_zero]

/-- The weight of a cube. -/
def weight (t : ℝ) : ℝ := ((1 + |t|) ^ 2)⁻¹

theorem weight_nonneg (t : ℝ) : 0 ≤ weight t := by unfold weight; positivity

theorem weight_sum : ∃ W : ℝ, 0 ≤ W ∧ ∀ M : ℕ, ∑ i ∈ Finset.range (2 * M + 1), weight ((i : ℝ) - M) ≤ W := by
  have h1 : Summable fun n : ℕ => weight n := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun n => ?_
    unfold weight
    rw [abs_of_nonneg (Nat.cast_nonneg n)]; push_cast; rw [one_div, add_comm (n : ℝ) 1]
  have h2 : Summable fun k : ℤ => weight k := by
    refine Summable.of_nat_of_neg (by simpa using h1) ?_
    refine h1.congr fun n => ?_
    unfold weight; push_cast; rw [abs_neg]
  refine ⟨∑' k : ℤ, weight k, tsum_nonneg fun k => weight_nonneg _, fun M => ?_⟩
  have e : ∑ i ∈ Finset.range (2 * M + 1), weight ((i : ℝ) - M) = ∑ k ∈ (Finset.range (2 * M + 1)).image fun i : ℕ => (i : ℤ) - M, weight k := by
    rw [Finset.sum_image fun a _ b _ h => by simpa using h]
    exact Finset.sum_congr rfl fun i _ => by push_cast; rfl
  rw [e]
  exact h2.sum_le_tsum _ fun k _ => weight_nonneg _

/-! ### Four directions -/

def bump (x : Space) : ℂ := ((∏ μ, hat (x μ) : ℝ) : ℂ)

theorem contDiff_bump : ContDiff ℝ ∞ bump := by
  have h : ContDiff ℝ ∞ fun x : Space => ∏ μ, hat (x μ) := contDiff_prod fun μ _ => contDiff_hat.comp (contDiff_euclidean.1 contDiff_id μ)
  exact Complex.ofRealCLM.contDiff.comp h

theorem bump_zero {x : Space} {μ : Fin 4} (h : 1 ≤ |x μ|) : bump x = 0 := by
  unfold bump; rw [Finset.prod_eq_zero (Finset.mem_univ μ) (hat_zero h), Complex.ofReal_zero]

theorem compact_bump : HasCompactSupport bump := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2) fun x hx => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨zero_le_two, ?_⟩
  calc ∑ μ, ‖x μ‖ ^ 2 ≤ ∑ _μ : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun μ _ => by
        have : |x μ| ≤ 1 := by by_contra h; exact hx (bump_zero (not_le.1 h).le)
        rw [Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) this
    _ = 2 ^ 2 := by norm_num

/-- The bump at `c` with scale `1/L`. -/
def bumpAt (L : ℝ) (c x : Space) : ℂ := bump (L • (x - c))

theorem contDiff_bumpAt (L : ℝ) (c : Space) : ContDiff ℝ ∞ (bumpAt L c) :=
  contDiff_bump.comp ((contDiff_id.sub contDiff_const).const_smul L)

theorem bumpAt_deriv (r : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, 1 ≤ L → ∀ c x : Space, ∀ m ≤ r, ‖iteratedFDeriv ℝ m (bumpAt L c) x‖ ≤ B * L ^ r := by
  let F : Test := ofCompact bump contDiff_bump compact_bump
  refine ⟨∑ m ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ 0 m F, Finset.sum_nonneg fun _ _ => apply_nonneg _ _, fun L hL c x m hm => ?_⟩
  have e : bumpAt L c = fun x => (bump ∘ (L • ContinuousLinearMap.id ℝ Space)) (x - c) := rfl
  rw [e, iteratedFDeriv_comp_sub, ContinuousLinearMap.iteratedFDeriv_comp_right _ contDiff_bump _ (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖L • ContinuousLinearMap.id ℝ Space‖ ≤ L := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun y => ?_
    show ‖L • y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have h2 : ‖iteratedFDeriv ℝ m bump ((L • ContinuousLinearMap.id ℝ Space) (x - c))‖ ≤ ∑ m ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ 0 m F := by
    have h3 := SchwartzMap.le_seminorm ℝ 0 m F ((L • ContinuousLinearMap.id ℝ Space) (x - c))
    rw [pow_zero, one_mul] at h3
    exact h3.trans (Finset.single_le_sum (f := fun m => SchwartzMap.seminorm ℝ 0 m F) (fun _ _ => apply_nonneg _ _) (by simp; omega))
  refine mul_le_mul h2 ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 m).trans (pow_le_pow_right₀ hL hm)

/-- The center of the cube `i`. -/
def center (a : ℝ) (M : ℕ) (i : Fin 4 → ℕ) : Space := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => a * ((i μ : ℝ) - M)

theorem center_apply (a : ℝ) (M : ℕ) (i : Fin 4 → ℕ) (μ : Fin 4) : center a M i μ = a * ((i μ : ℝ) - M) := rfl

/-- **Small pieces.** -/
theorem exists_split (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Test), HasCompactSupport f → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ (J : Finset (Fin 4 → ℕ)) (c : (Fin 4 → ℕ) → Space) (g : (Fin 4 → ℕ) → Test) (b : (Fin 4 → ℕ) → ℝ), f = ∑ i ∈ J, g i ∧
      (∀ i, tsupport (g i) ⊆ tsupport f ∧ ∀ x ∈ tsupport (g i), ∀ μ, |x μ - c i μ| ≤ a) ∧
      (∀ i, 0 ≤ b i ∧ ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j (g i) ≤ b i) ∧
      ∑ i ∈ J, b i ≤ C / a ^ (r + 8) * (Finset.Iic (8, r)).sup (schwartzSeminormFamily ℂ Space ℂ) f := by
  obtain ⟨B, hB, hD⟩ := bumpAt_deriv r
  obtain ⟨W, hW, hS⟩ := weight_sum
  refine ⟨2 ^ r * B * 2 ^ 16 * W ^ 4, by positivity, fun f hf a ha ha1 => ?_⟩
  set N := (Finset.Iic (8, r)).sup (schwartzSeminormFamily ℂ Space ℂ) f with hN
  have N0 : 0 ≤ N := apply_nonneg _ _
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_nat_ge (R / a)
  have hL : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  let u : (Fin 4 → ℕ) → Space → ℂ := fun i x => f x * bumpAt a⁻¹ (center a M i) x
  have hu1 : ∀ i, ContDiff ℝ ∞ (u i) := fun i => f.smooth'.mul (contDiff_bumpAt _ _)
  have hu2 : ∀ i, HasCompactSupport (u i) := fun i => hf.mul_right
  have near : ∀ i, tsupport (u i) ⊆ {x | ∀ μ, |x μ - center a M i μ| ≤ a} := fun i => by
    refine closure_minimal (fun x hx μ => ?_) ?_
    · by_contra h
      push Not at h
      refine hx (mul_eq_zero_of_right _ (bump_zero (μ := μ) ?_))
      rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 ha), inv_mul_eq_div, one_le_div ha]
      exact h.le
    · rw [Set.setOf_forall]
      exact isClosed_iInter fun μ => isClosed_le (by fun_prop) continuous_const
  refine ⟨Fintype.piFinset fun _ => Finset.range (2 * M + 1), center a M, fun i => ofCompact (u i) (hu1 i) (hu2 i),
    fun i => 2 ^ r * B * 2 ^ 16 * N / a ^ (r + 8) * ∏ μ, weight ((i μ : ℝ) - M), ?_, fun i => ⟨?_, near i⟩, fun i => ⟨?_, fun j hj => ?_⟩, ?_⟩
  · refine SchwartzMap.ext fun x => ?_
    have e0 : ∀ (J : Finset (Fin 4 → ℕ)) (g : (Fin 4 → ℕ) → Test), (∑ i ∈ J, g i) x = ∑ i ∈ J, g i x := fun J g => by
      classical
      induction J using Finset.induction_on with
      | empty => rfl
      | insert i J hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply, ih]
    rw [e0]
    show f x = ∑ i ∈ Fintype.piFinset fun _ => Finset.range (2 * M + 1), f x * bumpAt a⁻¹ (center a M i) x
    rw [← Finset.mul_sum]
    by_cases h0 : f x = 0
    · rw [h0, zero_mul]
    have hx : ∀ μ, |a⁻¹ * x μ| ≤ M := fun μ => by
      have h1 := hR (subset_tsupport _ h0)
      rw [mem_closedBall_zero_iff] at h1
      rw [abs_mul, abs_of_pos (inv_pos.2 ha), inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right ((PiLp.norm_apply_le x μ).trans h1) ha.le).trans hM
    have e : ∑ i ∈ Fintype.piFinset fun _ => Finset.range (2 * M + 1), bumpAt a⁻¹ (center a M i) x = 1 := by
      unfold bumpAt bump
      rw [← Complex.ofReal_sum]
      have : ∀ i : Fin 4 → ℕ, ∏ μ, hat ((a⁻¹ • (x - center a M i)) μ) = ∏ μ, hat (a⁻¹ * x μ - ((i μ : ℝ) - M)) := fun i =>
        Finset.prod_congr rfl fun μ _ => by
          rw [PiLp.smul_apply, PiLp.sub_apply, center_apply, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      simp only [this]
      rw [← Finset.prod_univ_sum (fun _ => Finset.range (2 * M + 1)) fun μ (i : ℕ) => hat (a⁻¹ * x μ - ((i : ℝ) - M)),
        Finset.prod_congr rfl fun μ _ => hat_sum (hx μ), Finset.prod_const_one, Complex.ofReal_one]
    rw [e, mul_one]
  · exact closure_mono fun x hx h => hx (by show f x * _ = 0; rw [h, zero_mul])
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun μ _ => weight_nonneg _)
  · have b0 : 0 ≤ 2 ^ r * B * 2 ^ 16 * N / a ^ (r + 8) * ∏ μ, weight ((i μ : ℝ) - M) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun μ _ => weight_nonneg _)
    refine SchwartzMap.seminorm_le_bound ℂ 0 j _ b0 fun x => ?_
    rw [pow_zero, one_mul]
    show ‖iteratedFDeriv ℝ j (u i) x‖ ≤ _
    by_cases hx : x ∈ tsupport (u i)
    swap
    · have : iteratedFDeriv ℝ j (u i) x = 0 := by
        by_contra h0; exact hx (support_iteratedFDeriv_subset j h0)
      rw [this, norm_zero]; exact b0
    have hx := near i hx
    have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (n := j) f.smooth' (contDiff_bumpAt a⁻¹ (center a M i)) x (by exact_mod_cast le_top)
    refine h1.trans ?_
    have w0 : ∀ μ, 0 < 1 + |(i μ : ℝ) - M| := fun μ => by positivity
    have h2 : ∏ μ, (1 + |(i μ : ℝ) - M|) ^ 2 ≤ (2 * a⁻¹ * (1 + ‖x‖)) ^ 8 := by
      have : ∀ μ, (1 + |(i μ : ℝ) - M|) ^ 2 ≤ (2 * a⁻¹ * (1 + ‖x‖)) ^ 2 := fun μ => by
        refine pow_le_pow_left₀ (w0 μ).le ?_ 2
        have h3 := hx μ
        rw [center_apply] at h3
        have h4 : |x μ| ≤ ‖x‖ := PiLp.norm_apply_le x μ
        have h5 : a * |(i μ : ℝ) - M| ≤ a + ‖x‖ := by
          rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
          have := abs_sub_abs_le_abs_sub (a * ((i μ : ℝ) - M)) (x μ)
          rw [abs_sub_comm] at this; linarith
        rw [mul_assoc, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ ha]
        nlinarith [norm_nonneg x]
      calc _ ≤ ∏ _μ : Fin 4, (2 * a⁻¹ * (1 + ‖x‖)) ^ 2 := Finset.prod_le_prod (fun μ _ => by positivity) fun μ _ => this μ
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have h3 : ∀ m ≤ j, ‖iteratedFDeriv ℝ m f x‖ ≤ 2 ^ 8 * N * (2 * a⁻¹) ^ 8 * ∏ μ, weight ((i μ : ℝ) - M) := fun m hm => by
      have h4 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (8, r)) (k := 8) (n := m) le_rfl (hm.trans hj) f x
      have h5 : 0 < ∏ μ, (1 + |(i μ : ℝ) - M|) ^ 2 := Finset.prod_pos fun μ _ => pow_pos (w0 μ) 2
      have e : ∏ μ, weight ((i μ : ℝ) - M) = (∏ μ, (1 + |(i μ : ℝ) - M|) ^ 2)⁻¹ := by unfold weight; rw [Finset.prod_inv_distrib]
      rw [e, ← div_eq_mul_inv, le_div_iff₀ h5]
      calc _ ≤ ‖iteratedFDeriv ℝ m f x‖ * (2 * a⁻¹ * (1 + ‖x‖)) ^ 8 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = (2 * a⁻¹) ^ 8 * ((1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ m f x‖) := by ring
        _ ≤ (2 * a⁻¹) ^ 8 * (2 ^ 8 * N) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have w1 : 0 ≤ ∏ μ, weight ((i μ : ℝ) - M) := Finset.prod_nonneg fun μ _ => weight_nonneg _
    calc _ ≤ ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * ((2 ^ 8 * N * (2 * a⁻¹) ^ 8 * ∏ μ, weight ((i μ : ℝ) - M)) * (B * a⁻¹ ^ r)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hm : m ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
          exact mul_le_mul (h3 m hm) (hD a⁻¹ hL _ x _ ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)
      _ = 2 ^ j * ((2 ^ 8 * N * (2 * a⁻¹) ^ 8 * ∏ μ, weight ((i μ : ℝ) - M)) * (B * a⁻¹ ^ r)) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
      _ ≤ 2 ^ r * ((2 ^ 8 * N * (2 * a⁻¹) ^ 8 * ∏ μ, weight ((i μ : ℝ) - M)) * (B * a⁻¹ ^ r)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (by positivity)
      _ = _ := by rw [pow_add, inv_pow]; field_simp
  · rw [← Finset.mul_sum, ← Finset.prod_univ_sum (fun _ => Finset.range (2 * M + 1)) fun μ (i : ℕ) => weight ((i : ℝ) - M)]
    calc _ ≤ 2 ^ r * B * 2 ^ 16 * N / a ^ (r + 8) * ∏ _μ : Fin 4, W :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun μ _ => Finset.sum_nonneg fun i _ => weight_nonneg _) fun μ _ => hS M) (by positivity)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

end Energy

/-- Decompose a compactly supported test into pieces with controlled total size. -/
theorem splitNode : SplitNode := by
  intro r
  obtain ⟨C, hC, H⟩ := Energy.exists_split r
  refine ⟨C, r+8, Finset.Iic (8,r), hC, fun f hf a ha ha1 => ?_⟩
  obtain ⟨J, b, g, d, eq, hs, hd, hsum⟩ := H f hf a ha ha1
  let e := J.equivFin.symm
  have reindex {A : Type} [AddCommMonoid A] (p : (Fin 4 → ℕ) → A) :
      ∑ i, p (e i) = ∑ j ∈ J, p j :=
    (e.sum_comp (fun j => p j.val)).trans (Finset.sum_attach J p)
  refine ⟨J.card, fun i => b (e i), fun i => g (e i), eq.trans (reindex g).symm, fun i => hs _, ?_⟩
  refine le_trans ?_ ((reindex d).trans_le hsum)
  exact Finset.sum_le_sum fun i _ => Seminorm.finset_sup_apply_le (hd _).1
    fun j hj => (hd _).2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

end
end TargetReconstruction.Periodic
