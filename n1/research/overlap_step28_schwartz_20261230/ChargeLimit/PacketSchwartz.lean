import ChargeLimit.MomentKernel

/-! Product tests belong to the full Schwartz space even without a
support restriction. A uniform estimate also covers arity zero. -/
noncomputable section
open Paper SchwartzKernel
open scoped ContDiff SchwartzMap
namespace ChargeLimit.Tubes
open Ordered

theorem prod_jet {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : E) (n : ℕ)
    (M : ι → ℝ) (hm : ∀ i j, j ≤ n → ‖iteratedFDeriv ℝ j (f i) x‖ ≤ M i)
    (s : Finset ι) (j : ℕ) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun y => ∏ i ∈ s, f i y) x‖ ≤ ∏ i ∈ s, 2^n * M i := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.prod_empty]
    by_cases h : j = 0
    · rw [h,norm_iteratedFDeriv_zero,norm_one]
    simp [iteratedFDeriv_const_of_ne h]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have hs : ContDiff ℝ ∞ (fun y => ∏ l ∈ s, f l y) :=
      contDiff_prod fun l _ => hf l
    refine (product_bound (hf i) hs x (n:=j) (P:=M i)
      (Q:=∏ l ∈ s, 2^n * M l) (fun a ha => hm i a (ha.trans hj))
      (fun a ha => ih a (ha.trans hj))).trans ?_
    rw [← mul_assoc]
    have hp (l) := (norm_nonneg _).trans (hm l 0 (Nat.zero_le _))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (hp _))
      (Finset.prod_nonneg fun l _ => mul_nonneg (by positivity) (hp l))

variable {k : ℕ}

lemma prod_weight (x : Points k) : ‖x‖ ≤ ∏ i, (1 + ‖x i‖) := by
  refine (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)).mpr fun i => ?_
  have h : ∏ j ∈ ({i} : Finset (Fin k)), (1 + ‖x j‖) ≤ ∏ j, (1 + ‖x j‖) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) (fun _ _ => by positivity)
      fun j _ _ => le_add_of_nonneg_right (norm_nonneg _)
  exact (show ‖x i‖ ≤ 1 + ‖x i‖ from le_add_of_nonneg_left zero_le_one).trans
    ((Finset.prod_singleton (f:=fun j => 1 + ‖x j‖) i).symm.le.trans h)

lemma projected_jet (f : Test) (i : Fin k) (x : Points k) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y : Points k => f (y i)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (x i)‖ := by
  let L : Points k →L[ℝ] X := ContinuousLinearMap.proj i
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]
    exact norm_le_pi_norm y i
  change ‖iteratedFDeriv ℝ j (⇑f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (f.smooth ⊤) x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl)

def packetTest (f : Fin k → Test) : 𝓢(Points k,ℂ) where
  toFun := packet f
  smooth' := packet_smooth f
  decay' a n := by
    let m := max a n
    refine ⟨∏ i, 2^n * (2^m * sn m (f i)),fun x => ?_⟩
    let M (i) := 2^m * sn m (f i) / (1 + ‖x i‖)^a
    have h (i j) (hj : j ≤ n) :
        ‖iteratedFDeriv ℝ j (fun y : Points k => f i (y i)) x‖ ≤ M i := by
      refine (projected_jet _ _ _ _).trans ?_
      exact (le_div_iff₀' (by positivity : 0 < (1+‖x i‖)^a)).mpr
        (pow_le_sn (le_max_left _ _) (hj.trans (le_max_right _ _)) (f i) (x i))
    have hq : ‖iteratedFDeriv ℝ n (packet f) x‖ ≤ ∏ i, 2^n * M i :=
      prod_jet (fun i (y : Points k) => f i (y i)) (fun i =>
        ((f i).smooth ⊤).comp (show ContDiff ℝ ∞ (fun y : Points k => y i) by fun_prop))
        x n M h Finset.univ n le_rfl
    simp only [M,← mul_div_assoc,Finset.prod_div_distrib,Finset.prod_pow] at hq
    have hp : 0 < (∏ i, (1+‖x i‖))^a :=
      pow_pos (Finset.prod_pos fun _ _ => by positivity) _
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (prod_weight x) a)
      (norm_nonneg _)).trans ((le_div_iff₀' hp).mp hq)

def productTest (f : Fin k → Test) : 𝓢(Bundle k,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee X k) (packetTest f)

lemma product_apply (f : Fin k → Test) (x : Bundle k) : productTest f x = ∏ j, f j (x j) := rfl

end ChargeLimit.Tubes
