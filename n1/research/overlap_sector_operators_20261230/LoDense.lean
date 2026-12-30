import LoClaim
import VcProjection

/-!
# Projected images of an unprojected total family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace LorentzCorner
variable {T : Theory}

theorem extend_fixed {ι : Type} {F : ι → T.H} (h : Dense ((Submodule.span ℂ (Set.range F)) : Set T.H))
    (A : SL2) (q : ∀ i, T.U.lor A (proj T (F i)) = (proj T (F i) : T.H)) :
    ∀ v : T.H, Fixed T v → T.U.lor A v = v := by
  have e : (fun x => T.U.lor A (project T x)) = fun x => project T x := by
    apply Continuous.ext_on h (by fun_prop) (by fun_prop)
    intro x hx
    change x ∈ Submodule.span ℂ (Set.range F) at hx
    change T.U.lor A (project T x) = project T x
    induction hx using Submodule.span_induction with
    | mem x r =>
      obtain ⟨i,rfl⟩ := r
      exact q i
    | zero => simp
    | add x y _ _ i j => rw [map_add,map_add,i,j]
    | smul z x _ i => rw [map_smul,map_smul,i]
  intro v p
  have g : T.U.lor A (proj T v) = (proj T v : T.H) := congrFun e v
  rwa [self p] at g

#print axioms LorentzCorner.extend_fixed
end LorentzCorner
