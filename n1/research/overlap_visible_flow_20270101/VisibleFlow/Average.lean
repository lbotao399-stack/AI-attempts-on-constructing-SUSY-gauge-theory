import ReadingFit.Turn

/-! A cyclic average over four terms. We only require periodicity of the two actions on the orbit of the input being tested. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
variable (A : Module.End ℂ Z) (G : Module.End ℂ Y) (F : Y →ₗ[ℂ] Z)

def average : Y →ₗ[ℂ] Z :=
  (4⁻¹ : ℂ) • (F + A.comp (F.comp (G.comp (G.comp G))) +
    A.comp (A.comp (F.comp (G.comp G))) + A.comp (A.comp (A.comp (F.comp G))))

theorem average_at (v : Y) :
    average A G F v = (4⁻¹ : ℂ) •
      (F v + A (F (G (G (G v)))) + A (A (F (G (G v)))) + A (A (A (F (G v))))) := rfl

theorem transport {v : Y} (e : G (G (G (G v))) = v)
    (k : A (A (A (A (F (G v))))) = F (G v)) :
    A (average A G F v) = average A G F (G v) := by
  rw [average_at,average_at,e,map_smul,map_add,map_add,map_add,k]
  congr 1
  abel

theorem unchanged {v : Y} (e : G (G (G (G v))) = v)
    (h : ∀ x, A (F x) = F (G x)) : average A G F v = F v := by
  rw [average_at]
  simp only [h,e]
  module

end VisibleFlow

#print axioms VisibleFlow.average_at
#print axioms VisibleFlow.transport
#print axioms VisibleFlow.unchanged
