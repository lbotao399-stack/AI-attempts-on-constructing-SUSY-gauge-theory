import CompactTensor

/-! The actual external tensor product on arbitrary joint Schwartz tests.
Leibniz estimates and the product max norm prove rapid decay in both sets of
variables, so this file discharges `JointTensor` rather than postulating it. -/
open scoped SchwartzMap Topology ContDiff
namespace Step18.Canonical
noncomputable section

private theorem norm_deriv_projection {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (f : 𝓢(F,ℂ)) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f.smooth ⊤) x (i:=n) (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- Weighted product derivative bound with explicit finite seminorms. -/
theorem tensor_weighted_term {k l : ℕ} (f : JointTest k) (g : JointTest l)
    (r i j : ℕ) (x : Configuration k × Configuration l) :
    ‖x‖^r * ‖iteratedFDeriv ℝ i f x.1‖ * ‖iteratedFDeriv ℝ j g x.2‖ ≤
      (SchwartzMap.seminorm ℂ r i f) * (SchwartzMap.seminorm ℂ 0 j g) +
      (SchwartzMap.seminorm ℂ 0 i f) * (SchwartzMap.seminorm ℂ r j g) := by
  rcases le_total ‖x.2‖ ‖x.1‖ with h|h
  · rw [Prod.norm_def, max_eq_left h]
    calc
      _ ≤ (SchwartzMap.seminorm ℂ r i f) * (SchwartzMap.seminorm ℂ 0 j g) :=
        mul_le_mul (f.le_seminorm ℂ r i x.1) (g.norm_iteratedFDeriv_le_seminorm ℂ j x.2)
          (norm_nonneg _) (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [Prod.norm_def, max_eq_right h]
    calc
      _ = ‖iteratedFDeriv ℝ i f x.1‖ * (‖x.2‖^r * ‖iteratedFDeriv ℝ j g x.2‖) := by ring
      _ ≤ (SchwartzMap.seminorm ℂ 0 i f) * (SchwartzMap.seminorm ℂ r j g) :=
        mul_le_mul (f.norm_iteratedFDeriv_le_seminorm ℂ i x.1) (g.le_seminorm ℂ r j x.2)
          (by positivity) (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Schwartz tensor product on Cartesian configuration spaces. -/
def productSchwartz {k l : ℕ} (f : JointTest k) (g : JointTest l) :
    𝓢(Configuration k × Configuration l,ℂ) where
  toFun x := f x.1 * g x.2
  smooth' := ((f.smooth ⊤).comp (by fun_prop)).mul ((g.smooth ⊤).comp (by fun_prop))
  decay' := by
    intro r n
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      ((SchwartzMap.seminorm ℂ r i f) * (SchwartzMap.seminorm ℂ 0 (n-i) g) +
       (SchwartzMap.seminorm ℂ 0 i f) * (SchwartzMap.seminorm ℂ r (n-i) g)), ?_⟩
    intro x
    have hmul := norm_iteratedFDeriv_mul_le
      ((f.smooth ⊤).comp (show ContDiff ℝ ∞ (Prod.fst : Configuration k × Configuration l → Configuration k) by fun_prop))
      ((g.smooth ⊤).comp (show ContDiff ℝ ∞ (Prod.snd : Configuration k × Configuration l → Configuration l) by fun_prop))
      x (n:=n) (by exact_mod_cast le_top)
    apply le_trans (mul_le_mul_of_nonneg_left hmul (by positivity))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hf := norm_deriv_projection (ContinuousLinearMap.fst ℝ (Configuration k) (Configuration l))
      (ContinuousLinearMap.norm_fst_le _ _ _) f i x
    have hg := norm_deriv_projection (ContinuousLinearMap.snd ℝ (Configuration k) (Configuration l))
      (ContinuousLinearMap.norm_snd_le _ _ _) g (n-i) x
    have ht := tensor_weighted_term f g r i (n-i) x
    change ‖x‖^r * ((n.choose i:ℝ) * _ * _) ≤ _
    calc
      _ ≤ ‖x‖^r * ((n.choose i:ℝ) * ‖iteratedFDeriv ℝ i f x.1‖ *
          ‖iteratedFDeriv ℝ (n-i) g x.2‖) := by gcongr <;> assumption
      _ = (n.choose i:ℝ) * (‖x‖^r * ‖iteratedFDeriv ℝ i f x.1‖ *
          ‖iteratedFDeriv ℝ (n-i) g x.2‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

/-- Actual joint Schwartz concatenation, including arbitrary within-half contacts. -/
def schwartzTensor {k l : ℕ} (f : JointTest k) (g : JointTest l) : JointTest (k+l) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitCLE k l) (productSchwartz f g)

@[simp] theorem schwartzTensor_apply {k l : ℕ} (f : JointTest k) (g : JointTest l)
    (x : Configuration (k+l)) :
    schwartzTensor f g x =
      f (fun j => x (Fin.castAdd l j)) * g (fun j => x (Fin.natAdd k j)) := rfl

/-- This is an implementation, not a hypothesis. -/
def actualJointTensor : JointTensor := ⟨@schwartzTensor, @schwartzTensor_apply⟩

#print axioms tensor_weighted_term
#print axioms productSchwartz
#print axioms actualJointTensor
end
end Step18.Canonical
