import QlData

/-!
# Compact graded variations, with no assumption on an unbounded domain extension
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

structure Row (T : Theory) (A : Module.End ℂ T.U.smooth) : Prop where
  kills : ∀ v : T.U.smooth, Fixed T v → A v = 0
  insert : ∀ V : T.L, ∃ D : T.L, ∀ g : Test, HasCompactSupport g →
    ∀ u : T.U.smooth, A (T.field V g u) =
      T.field (T.par V) g (A u) + T.field D g u

def Dual (T : Theory) (A C : Module.End ℂ T.U.smooth) : Prop :=
  ∀ v w : T.U.smooth, ⟪(w : T.H),(A v : T.H)⟫_ℂ = ⟪(C w : T.H),(v : T.H)⟫_ℂ

theorem insert_of_variation {A : Module.End ℂ T.U.smooth} {V D : T.L} {g : Test}
    (e : A * T.field V g - T.field (T.par V) g * A = T.field D g)
    (u : T.U.smooth) :
    A (T.field V g u) = T.field (T.par V) g (A u) + T.field D g u := by
  have q := congrArg (fun X : Module.End ℂ T.U.smooth => X u) e
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at q
  rw [← q]
  abel

#print axioms ChargeLift.Row
#print axioms ChargeLift.Dual
#print axioms ChargeLift.insert_of_variation
end ChargeLift
