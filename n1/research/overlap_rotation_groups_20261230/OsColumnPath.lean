import OsAvoid
import OsBlend

/-!
# Connecting arbitrary endpoints by a path with a regular lower entry
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {x y : available}

theorem bridge (a b : ℂ) :
    ∃ g : I → ℂ, Continuous g ∧ g 0 = a ∧ g 1 = b ∧
      ∀ t, t ≠ 0 → t ≠ 1 → g t ≠ 0 := by
  have e : Continuous (fun s => blend s a b) :=
    blend_continuous continuous_id continuous_const continuous_const
  obtain ⟨g,c,o,i,_,h⟩ := avoid_zero _ e 1 zero_lt_one
  exact ⟨g,c,o.trans (blend_zero a b),i.trans (blend_one a b),h⟩

theorem available_paths : PathConnectedSpace available := by
  refine ⟨⟨encode 1⟩,?_⟩
  intro x y
  obtain ⟨g,c,o,i,h⟩ := bridge x.val.2.1 y.val.2.1
  let f := fun t => (blend t x.val.1 y.val.1,g t,blend t x.val.2.2 y.val.2.2)
  have b : Continuous f :=
    (blend_continuous continuous_id continuous_const continuous_const).prodMk
      (c.prodMk (blend_continuous continuous_id continuous_const continuous_const))
  obtain ⟨p,_⟩ := parameter_path (x := x) (y := y) f b (by simp [f,o,blend_zero])
    (by simp [f,i,blend_one]) (fun t u v => Or.inr (h t u v))
  exact ⟨p⟩

#print axioms OsReflection.bridge
#print axioms OsReflection.available_paths
end OsReflection
