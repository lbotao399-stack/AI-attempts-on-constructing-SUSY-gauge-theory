import TargetThinPolynomials.Budget

/-! Concatenate the catalogues for a sum and take their ordered product for a product. The field is sampled once. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
theorem costs.add (ha : costs q B A) (hc : costs q' B' A') :
    costs (max q q') (B + B') (A + A') := by
  obtain ⟨ι,f,p,b,hp,hn,hs,hu⟩ := ha
  obtain ⟨κ,g,p',b',hp',hn',hs',hu'⟩ := hc
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim p p',Sum.elim b b',?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact (hp i).trans (le_max_left _ _)
    · exact (hp' j).trans (le_max_right _ _)
  · rintro (i|j)
    · exact hn i
    · exact hn' j
  · rw [Fintype.sum_sum_type]
    exact add_le_add hs hs'
  · intro U
    obtain ⟨u,h,e⟩ := hu U
    obtain ⟨v,h',e'⟩ := hu' U
    refine ⟨Sum.elim u v,?_,?_⟩
    · rintro (i|j)
      · exact h i
      · exact h' j
    · rw [Fintype.sum_sum_type, Pi.add_apply, e, e']
      rfl

theorem costs.mul (ha : costs q B A) (hc : costs q' B' A') :
    costs (q+q') (B*B') (A * A') := by
  have hB := ha.nonneg
  obtain ⟨ι,f,p,b,hp,hn,hs,hu⟩ := ha
  obtain ⟨κ,g,p',b',hp',hn',hs',hu'⟩ := hc
  refine ⟨ι × κ,inferInstance,fun i => p i.1 ++ p' i.2,
    fun i => b i.1 * b' i.2,?_,fun i => mul_nonneg (hn _) (hn' _),?_,?_⟩
  · intro i
    rw [List.length_append]
    exact Nat.add_le_add (hp _) (hp' _)
  · rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    exact mul_le_mul hs hs' (Finset.sum_nonneg fun j _ => hn' j) hB
  · intro U
    obtain ⟨u,h,e⟩ := hu U
    obtain ⟨v,h',e'⟩ := hu' U
    refine ⟨fun i => u i.1 * v i.2,?_,?_⟩
    · intro i
      rw [norm_mul]
      exact mul_le_mul (h _) (h' _) (norm_nonneg _) (hn _)
    · rw [Fintype.sum_prod_type, Pi.mul_apply, e, e', Finset.sum_mul_sum]
      simp only [word_append, smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm (v j)]

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.costs.add
#print axioms TargetThinPolynomials.costs.mul
