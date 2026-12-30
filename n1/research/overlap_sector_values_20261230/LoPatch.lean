import LoShift

/-!
# Project each uncentered analytic germ, with changes of center on the real axis
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory MixedVacuum VacuumCorner LorentzCorner
namespace LorentzGerm
variable {T : Theory} {K : ℝ → T.H →L[ℂ] T.H} {F : ℝ → T.H}

theorem project_patch (h : Heat T K) (g : Patch T K F) :
    Disc T (fun a => project T (F a)) := by
  constructor
  · intro a
    rcases g.1 a with e | e <;> simp only [e,map_neg,norm_neg]
  · intro a
    obtain ⟨δ,p,W,d,r⟩ := g.2 a
    refine ⟨δ,p,(project T) ∘ W,(project T).differentiable.comp_differentiableOn d,?_⟩
    intro t k
    obtain ⟨j,z⟩ := r t k
    constructor
    · exact congrArg Subtype.val (shift h _ (canonical T) _ _ j)
    · rw [Function.comp_apply,z]
      exact (projection T _ _).symm

#print axioms LorentzGerm.project_patch
end LorentzGerm
