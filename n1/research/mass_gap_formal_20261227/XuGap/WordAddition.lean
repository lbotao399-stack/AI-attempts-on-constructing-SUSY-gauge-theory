import XuGap.WordMaps

/-!
# Adding two expansions with independent truncations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : WilsonWord E)

theorem WilsonWord.smaller_exponent :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ∀ r, r ≤ δ →
      ‖A.R t‖ ≤ C * Real.exp (-r*t) := by
  obtain ⟨C,δ,hδ,h⟩ := A.decay
  refine ⟨|C|,δ,hδ,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht h₀
  intro r hr
  exact ht.trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hr) h₀))
    (Real.exp_pos _).le (abs_nonneg _))

def WilsonWord.join : WilsonWord E where
  n := A.n+B.n
  c := Fin.append A.c B.c
  O := Fin.append A.O B.O
  R t := A.R t + B.R t
  local_c i := by
    cases i using Fin.addCases
    · rw [Fin.append_left]
      exact A.local_c _
    rw [Fin.append_right]
    exact B.local_c _
  local_R _ h := (A.local_R _ h).add (B.local_R _ h)
  measurable := A.measurable.add B.measurable
  decay := by
    obtain ⟨C,δ,hδ,h⟩ := A.smaller_exponent
    obtain ⟨D,ε,hε,g⟩ := B.smaller_exponent
    refine ⟨C+D,min δ ε,lt_min hδ hε,?_⟩
    filter_upwards [h,g] with t ht gt
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (ht _ (min_le_left _ _)) (gt _ (min_le_right _ _)))

theorem WilsonWord.join_apply (t : ℝ) : (A.join B).field t = A.field t + B.field t := by
  simp only [field,join,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  abel

#print axioms XuGap.WilsonWord.smaller_exponent
#print axioms XuGap.WilsonWord.join_apply

end XuGap
