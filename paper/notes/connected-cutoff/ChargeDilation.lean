import ChargeCoreAll

/-! # Actual cutoff dilations in Schwartz seminorms -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)

def chargeDilation (R : ℕ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : Space => WithLp.toLp 2 (fun i : Fin 4 =>
        if i = 3 then x i else x i / ((R:ℝ)+1))
      map_add' := by
        intro x y
        ext i
        by_cases hi : i = 3 <;> simp [hi,add_div]
      map_smul' := by
        intro z x
        ext i
        by_cases hi : i = 3 <;> simp [hi,mul_div_assoc] }

theorem chargeDilation_apply (R : ℕ) (x : Space) (i : Fin 4) :
    chargeDilation R x i = if i = 3 then x i else x i / ((R:ℝ)+1) := rfl

theorem chargeDilation_norm (R : ℕ) :
    ‖chargeDilation R‖ ≤ 1 ∧ ∀ x : Space, ‖x‖ ≤ ((R:ℝ)+1)*‖chargeDilation R x‖ := by
  have hr : 1 ≤ (R:ℝ)+1 := by simp
  have hp := zero_lt_one.trans_le hr
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [chargeDilation_apply]
    split
    · exact le_rfl
    · rw [div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ hr)
  · intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [chargeDilation_apply]
    split
    · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr)
    · rw [← mul_pow,mul_div_cancel₀ _ hp.ne']

namespace IsChargeSequence

theorem seminorm_bound {h : ℕ → Test} (hh : IsChargeSequence h) (k n R : ℕ) :
    SchwartzMap.seminorm ℂ k n (h R) ≤ ((R:ℝ)+1)^k * SchwartzMap.seminorm ℂ k n (h 0) := by
  obtain ⟨b,_,_,_,_,he⟩ := hh.profiles
  have he' : ⇑(h R) = (h 0) ∘ chargeDilation R := by
    funext x
    have hi (j : Fin 3) : j.castSucc ≠ (3:Fin 4) := by fin_cases j <;> decide
    simp [he,chargeProfile,chargeDilation_apply,hi]
  apply SchwartzMap.seminorm_le_bound ℂ k n _ (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro x
  have hl : ‖iteratedFDeriv ℝ n (h R) x‖ ≤
      ‖iteratedFDeriv ℝ n (h 0) (chargeDilation R x)‖ := by
    rw [he',(chargeDilation R).iteratedFDeriv_comp_right ((h 0).smooth n) x le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    apply mul_le_of_le_one_right (norm_nonneg _)
    simpa using (pow_le_one₀ (norm_nonneg _) (chargeDilation_norm R).1 (n:=n))
  calc
    _ ≤ (((R:ℝ)+1)*‖chargeDilation R x‖)^k * ‖iteratedFDeriv ℝ n (h 0) (chargeDilation R x)‖ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((chargeDilation_norm R).2 x) _)
        hl (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k n (h 0) _) (by positivity)

theorem rapid_smul {h : ℕ → Test} (hh : IsChargeSequence h) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, Tendsto (fun R : ℕ => ((R:ℝ)+1)^k * c R) atTop (𝓝 0)) :
    Tendsto (fun R => c R • h R) atTop (𝓝 0) := by
  apply ((schwartz_withSeminorms ℂ Space ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε hε
  have ht := (hc k).abs.mul_const (SchwartzMap.seminorm ℂ k n (h 0))
  rw [abs_zero,zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with R hR
  rw [sub_zero,← algebraMap_smul ℂ, map_smul_eq_mul,RCLike.algebraMap_eq_ofReal,RCLike.norm_ofReal]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((R:ℝ)+1)^k),mul_comm _ |c R|,mul_assoc] at hR
  exact (mul_le_mul_of_nonneg_left (hh.seminorm_bound k n R) (abs_nonneg _)).trans_lt hR

end IsChargeSequence

namespace IsWightman

/-- An arbitrarily small inverse-power error controls the norm of the
regulated adjoint on a fixed bra using only Wightman regularity. -/
theorem adjoint_cutoff_rapid (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (ψ : T.domain) {h : ℕ → Test} (hh : IsChargeSequence h)
    {c : ℕ → ℝ} (hc : ∀ k : ℕ, Tendsto (fun R : ℕ => ((R:ℝ)+1)^k * c R) atTop (𝓝 0)) :
    Tendsto (fun R => |c R| * ‖(T.conjugateReg z y (h R) α ψ:T.H)‖) atTop (𝓝 0) := by
  let J := hw.adjointVacuumMap z y 3 (Fin.castAdd 2 α) ψ
  have hJ : Continuous (fun f => (J f : T.H)) := by
    refine hw.strong_schwartz (T.domain.subtype.comp J) (fun χ => ?_)
    have he := (hw.adjointVacuumMap_tempered z y 3 (Fin.castAdd 2 α) ψ χ).star
    simp only [← starRingEnd_apply,inner_conj_symm] at he
    exact he
  have he := ((hJ.tendsto _).comp (hh.rapid_smul hc)).norm
  simp only [Function.comp_def,map_zero,J.map_smul_of_tower,Submodule.coe_zero,norm_zero,
    Submodule.coe_smul_of_tower,norm_smul,Real.norm_eq_abs] at he
  unfold J at he
  simp only [adjointVacuumMap_apply] at he
  exact he

end IsWightman
end
end Paper
