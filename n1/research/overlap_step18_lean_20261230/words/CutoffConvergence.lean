import CompactCutoff

/-! Full Schwartz-topology convergence for the actual growing compact cutoffs.
The cutoff has fixed outer/inner radius ratio. Derivatives of its defect from
one are uniformly bounded; the error is identically zero on the inner ball,
and outside it one extra Schwartz weight pays an inverse radius. -/
open scoped SchwartzMap Topology ContDiff
open Filter
namespace Step18.Canonical
noncomputable section

def cutoffDefect (k n : ℕ) (x : Configuration k) : ℂ :=
  (growingBump k n x : ℂ) - 1

@[simp] theorem cutoffDefect_smooth (k n : ℕ) : ContDiff ℝ ∞ (cutoffDefect k n) :=
  ((Complex.ofRealCLM.contDiff).comp (growingBump k n).contDiff).sub contDiff_const

/-- Fixed outer/inner ratio means all defects are dilations of one fixed defect. -/
theorem cutoffDefect_scale (k n : ℕ) (x : Configuration k) :
    cutoffDefect k n x = cutoffDefect k 0 (((n:ℝ)+1)⁻¹ • x) := by
  unfold cutoffDefect
  congr 2
  rw [(growingBump k n).apply, (growingBump k 0).apply]
  simp [growingBump, show 2*((n:ℝ)+1)/((n:ℝ)+1)=2 by
    have h : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp]

/-- All derivatives of the fixed cutoff defect are bounded globally.
Unlike the bump itself, the defect is not compactly supported. -/
theorem fixed_defect_derivative_bound (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Configuration k,
      ‖iteratedFDeriv ℝ j (cutoffDefect k 0) x‖ ≤ C := by
  let χ : JointTest k :=
    ((growingBump k 0).hasCompactSupport.comp_left (g:=fun r : ℝ => (r:ℂ)) (by simp)).toSchwartzMap
      ((Complex.ofRealCLM.contDiff).comp (growingBump k 0).contDiff)
  have hχ : ∀ x : Configuration k, χ x = (growingBump k 0 x : ℂ) := fun _ => rfl
  have hdef : cutoffDefect k 0 = fun x => χ x - 1 := by
    funext x
    unfold cutoffDefect
    rw [hχ]
  cases j with
  | zero =>
    refine ⟨(SchwartzMap.seminorm ℂ 0 0 χ)+1,by positivity,?_⟩
    intro x
    rw [hdef, norm_iteratedFDeriv_zero]
    calc
      _ ≤ ‖χ x‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by
        have h := χ.norm_iteratedFDeriv_le_seminorm ℂ 0 x
        simpa [norm_iteratedFDeriv_zero] using add_le_add_right h 1
  | succ j =>
    refine ⟨SchwartzMap.seminorm ℂ 0 (j+1) χ,by positivity,?_⟩
    intro x
    rw [hdef]
    change ‖iteratedFDeriv ℝ (j+1) ((χ : Configuration k → ℂ) - fun _ => 1) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((χ.smooth (j+1)).contDiffAt) contDiffAt_const,
      iteratedFDeriv_succ_const]
    simpa using χ.norm_iteratedFDeriv_le_seminorm ℂ (j+1) x

/-- Uniform all-order derivative bound of the whole family. -/
theorem cutoff_defect_uniform_derivative (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Configuration k),
      ‖iteratedFDeriv ℝ j (cutoffDefect k n) x‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := fixed_defect_derivative_bound k j
  refine ⟨C,hC,?_⟩
  intro n x
  let L : Configuration k →L[ℝ] Configuration k :=
    ((n:ℝ)+1)⁻¹ • ContinuousLinearMap.id ℝ (Configuration k)
  have hL : ‖L‖ ≤ 1 := by
    change ‖((n:ℝ)+1)⁻¹ • ContinuousLinearMap.id ℝ (Configuration k)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_one₀
    · have : (1:ℝ) ≤ (n:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) n; linarith
      exact inv_le_one_of_one_le₀ this
    · positivity
    · exact ContinuousLinearMap.norm_id_le
  have he : cutoffDefect k n = cutoffDefect k 0 ∘ L := by
    funext y
    exact cutoffDefect_scale k n y
  rw [he, L.iteratedFDeriv_comp_right (cutoffDefect_smooth k 0) x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans (hbound (L x))

/-- Interior all-order vanishing of the cutoff error, not just pointwise zero. -/
theorem cutoff_error_derivative_zero {k : ℕ} (N m : ℕ) (f : JointTest k)
    (x : Configuration k) (hx : ‖x‖ < (N:ℝ)+1) :
    iteratedFDeriv ℝ m (⇑(compactCutoff N f - f)) x = 0 := by
  have hball : Metric.ball (0 : Configuration k) ((N:ℝ)+1) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have he : (⇑(compactCutoff N f - f) : Configuration k → ℂ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hball] with y hy
    have hy' : ‖y‖ < (N:ℝ)+1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    simp [compactCutoff_one_on_ball N f y hy'.le]
  have h := (he.iteratedFDeriv ℝ m).eq_of_nhds
  simpa only [iteratedFDeriv_zero, Pi.zero_apply] using h

/-- Multiplication by the cutoff defect has uniformly bounded weighted derivative
seminorms for each fixed original Schwartz test, every order and every weight. -/
theorem cutoff_error_uniform_weight {k : ℕ} (r m : ℕ) (f : JointTest k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) (x : Configuration k),
      ‖x‖^r * ‖iteratedFDeriv ℝ m (⇑(compactCutoff N f - f)) x‖ ≤ A := by
  choose C hC hbound using cutoff_defect_uniform_derivative k
  refine ⟨∑ i ∈ Finset.range (m+1), (m.choose i:ℝ) * C i *
    (SchwartzMap.seminorm ℂ r (m-i) f), ?_,?_⟩
  · apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (by positivity)
  intro N x
  have he : (⇑(compactCutoff N f - f) : Configuration k → ℂ) =
      fun y => cutoffDefect k N y * f y := by
    funext y
    simp [cutoffDefect, sub_mul]
  rw [he]
  have hmul := norm_iteratedFDeriv_mul_le (cutoffDefect_smooth k N) (f.smooth ⊤) x
    (n:=m) (by exact_mod_cast le_top)
  apply le_trans (mul_le_mul_of_nonneg_left hmul (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hf := f.le_seminorm ℂ r (m-i) x
  calc
    _ = (m.choose i:ℝ) * ‖iteratedFDeriv ℝ i (cutoffDefect k N) x‖ *
        (‖x‖^r * ‖iteratedFDeriv ℝ (m-i) f x‖) := by ring
    _ ≤ (m.choose i:ℝ) * C i * (SchwartzMap.seminorm ℂ r (m-i) f) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hbound i N x) (Nat.cast_nonneg _)) hf
        (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hC i))

/-- One additional original Schwartz decay weight supplies an explicit inverse
radius rate for every Schwartz seminorm of the compact approximation error. -/
theorem cutoff_error_seminorm_rate {k : ℕ} (r m : ℕ) (f : JointTest k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ,
      SchwartzMap.seminorm ℂ r m (compactCutoff N f - f) ≤ A/((N:ℝ)+1) := by
  obtain ⟨A,hA,hbound⟩ := cutoff_error_uniform_weight (r+1) m f
  refine ⟨A,hA,?_⟩
  intro N
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  by_cases hx : ‖x‖ < (N:ℝ)+1
  · rw [cutoff_error_derivative_zero N m f x hx, norm_zero, mul_zero]
    positivity
  · have hR : (0:ℝ) < (N:ℝ)+1 := by positivity
    apply (le_div_iff₀ hR).2
    calc
      _ ≤ ‖x‖^r * ‖iteratedFDeriv ℝ m (⇑(compactCutoff N f - f)) x‖ * ‖x‖ := by
        gcongr
        exact le_of_not_gt hx
      _ = ‖x‖^(r+1) * ‖iteratedFDeriv ℝ m (⇑(compactCutoff N f - f)) x‖ := by
        rw [pow_succ]
        ring
      _ ≤ A := hbound N x

/-- Actual support-preserving smooth compact cutoff convergence in full
Schwartz topology, not only pointwise convergence or compact-local smoothness. -/
theorem compactCutoff_tendsto {k : ℕ} (f : JointTest k) :
    Tendsto (fun N : ℕ => compactCutoff N f) atTop (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ (Configuration k) ℂ).tendsto_nhds]
  rintro ⟨r,m⟩ ε hε
  obtain ⟨A,hA,hbound⟩ := cutoff_error_seminorm_rate r m f
  obtain ⟨N,hN⟩ := exists_nat_gt (A/ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcast : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hR : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hlt : A/((n:ℝ)+1) < ε := by
    apply (div_lt_iff₀ hR).2
    have hN' := (div_lt_iff₀ hε).1 hN
    nlinarith
  exact (hbound n).trans_lt hlt

#print axioms cutoff_error_derivative_zero
#print axioms cutoff_error_uniform_weight
#print axioms cutoff_error_seminorm_rate
#print axioms compactCutoff_tendsto

#print axioms cutoffDefect_scale
#print axioms fixed_defect_derivative_bound
#print axioms cutoff_defect_uniform_derivative
end
end Step18.Canonical
