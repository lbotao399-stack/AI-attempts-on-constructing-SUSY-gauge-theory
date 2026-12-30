import TargetReflection

/-! Full finite formal field reflection involution, including all 64 formal
strength labels on the Target carrier. -/
open Matrix Complex
namespace Step18.Canonical
noncomputable section

def fieldSplit : Paper.Field ≃ Bool ⊕ (Fin 4 × Fin 4 × Fin 4) where
  toFun
    | .bilinear u => .inl u
    | .strength r s a => .inr (r,s,a)
  invFun
    | .inl u => .bilinear u
    | .inr (r,s,a) => .strength r s a
  left_inv := by intro l; cases l <;> rfl
  right_inv := by intro l; cases l <;> rfl

lemma field_sum (f : Paper.Field → ℂ) :
    (∑ l, f l) = (∑ u : Bool, f (.bilinear u)) +
      ∑ r : Fin 4, ∑ s : Fin 4, ∑ a : Fin 4, f (.strength r s a) := by
  rw [show (∑ l, f l) = ∑ x, f (fieldSplit.symm x) from
    Fintype.sum_equiv fieldSplit _ _ (fun l => by simp)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Fintype.sum_prod_type]
  rfl

@[simp] theorem axisSign_star (a i : Fin 4) : star (axisSign a i) = axisSign a i := by
  unfold axisSign; split <;> simp

@[simp] theorem axisSign_mul_self (a i : Fin 4) : axisSign a i * axisSign a i = 1 := by
  unfold axisSign; split <;> simp

theorem field_reflection_sum_involutive (a : Fin 4) (x y : Paper.Field) :
    (∑ z, star (targetReflectionCoeff a x z) * targetReflectionCoeff a z y) =
      if x = y then 1 else 0 := by
  rw [field_sum]
  cases x with
  | bilinear u =>
    cases y with
    | bilinear v =>
      cases u <;> cases v <;> simp [targetReflectionCoeff]
    | strength r s b => simp [targetReflectionCoeff]
  | strength r s b =>
    cases y with
    | bilinear u => simp [targetReflectionCoeff]
    | strength r' s' b' =>
      by_cases hr : r = r'
      · subst r'
        by_cases hs : s = s'
        · subst s'
          simp only [targetReflectionCoeff, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
          have he (i j k : Fin 4) :
              star (if r=i ∧ s=j then axisSign a r * axisSign a s * targetSpinReflection a b k else 0) *
                (if i=r ∧ j=s then axisSign a i * axisSign a j * targetSpinReflection a k b' else 0) =
                if r=i ∧ s=j then star (targetSpinReflection a b k) * targetSpinReflection a k b' else 0 := by
            by_cases h : r=i ∧ s=j
            · obtain ⟨rfl,rfl⟩ := h
              simp only [and_self, if_true, star_mul, axisSign_star]
              calc
                _ = (axisSign a r * axisSign a r) * (axisSign a s * axisSign a s) *
                    (star (targetSpinReflection a b k) * targetSpinReflection a k b') := by ring
                _ = _ := by simp
            · simp [h]
          simp_rw [he]
          simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero]
          have h := congrFun (congrFun (targetSpinReflection_involutive a) b) b'
          simpa [Matrix.mul_apply,Matrix.one_apply] using h
        · have h (i j k : Fin 4) :
              star (targetReflectionCoeff a (.strength r s b) (.strength i j k)) *
                targetReflectionCoeff a (.strength i j k) (.strength r s' b') = 0 := by
            by_cases h : r=i ∧ s=j <;> simp [targetReflectionCoeff,h]
            obtain ⟨rfl,rfl⟩ := h
            simp [hs]
          simp_rw [h]
          simp [targetReflectionCoeff,hs]
      · have h (i j k : Fin 4) :
            star (targetReflectionCoeff a (.strength r s b) (.strength i j k)) *
              targetReflectionCoeff a (.strength i j k) (.strength r' s' b') = 0 := by
          by_cases h : r=i ∧ s=j <;> simp [targetReflectionCoeff,h]
          obtain ⟨rfl,rfl⟩ := h
          simp [hr]
        simp_rw [h]
        simp [targetReflectionCoeff,hr]

#print axioms field_reflection_sum_involutive
end
end Step18.Canonical
