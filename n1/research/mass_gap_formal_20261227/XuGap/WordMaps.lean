import XuGap.RadialDescent

/-!
# Linear changes of weighted Wilson kernels
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : WilsonWord E)

def WilsonWord.post (L : E →L[ℂ] F) : WilsonWord F where
  n := A.n
  c := A.c
  O i := L (A.O i)
  R t := L (A.R t)
  local_c := A.local_c
  local_R t ht := tested_integrable L (A.local_R t ht)
  measurable := (L.integrable_comp A.integrable).aestronglyMeasurable
  decay := by
    obtain ⟨C,δ,hδ,h⟩ := A.decay
    refine ⟨‖L‖ * C,δ,hδ,?_⟩
    filter_upwards [h] with t ht
    rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

theorem WilsonWord.post_apply (L : E →L[ℂ] F) (t : ℝ) :
    (A.post L).field t = L (A.field t) := by
  simp only [field,post,map_add,map_smul,map_sum]

def WilsonWord.times (c : ℂ) := A.post (c • ContinuousLinearMap.id ℂ E)

theorem WilsonWord.times_apply (c : ℂ) (t : ℝ) :
    (A.times c).field t = c • A.field t := by
  rw [times,post_apply]
  rfl

#print axioms XuGap.WilsonWord.post_apply
#print axioms XuGap.WilsonWord.times_apply

end XuGap
