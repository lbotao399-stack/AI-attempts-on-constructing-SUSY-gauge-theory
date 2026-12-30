import ToVSpace
import CoreWords
import ChVBorel

/-! Invariance under all translation spectral multipliers, by polarization. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace EuclideanTotal
variable {T : Theory}

theorem move_mem (r : LocalCore.Translations T) (x : E4) {v : T.H}
    (h : v ∈ space T) : T.U.trans x v ∈ space T := by
  let M := T.localVectors.map T.U.smooth.subtype
  have e : MapsTo (T.U.trans x) (M : Set T.H) (space T : Set T.H) := by
    rintro _ ⟨u,m,rfl⟩
    exact M.le_topologicalClosure ⟨T.U.move x u,LocalCore.stable r u m x,rfl⟩
  exact e.closure_left (T.U.trans x).continuous (closed T) h

theorem orthogonal {v : T.H} (h : ∀ w ∈ (space T)ᗮ, ⟪w,v⟫_ℂ = 0) : v ∈ space T := by
  haveI : CompleteSpace (space T) := (closed T).completeSpace_coe
  exact (space T).orthogonal_orthogonal ▸ (show v ∈ (space T)ᗮᗮ from h)

theorem symbol_mem (r : LocalCore.Translations T) (B : T.U.BorelCalculus) {f}
    (hf : BddSymbol f) {v : T.H} (h : v ∈ space T) : B.read f v ∈ space T := by
  apply orthogonal
  intro w hw
  exact symbol_zero B hf fun x => Submodule.inner_left_of_mem_orthogonal (move_mem r x h) hw

#print axioms EuclideanTotal.move_mem
#print axioms EuclideanTotal.orthogonal
#print axioms EuclideanTotal.symbol_mem
end EuclideanTotal
