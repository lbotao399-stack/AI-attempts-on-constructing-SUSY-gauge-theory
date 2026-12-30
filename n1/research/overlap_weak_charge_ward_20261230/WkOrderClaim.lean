import WkTarget

/-!
# From stabilized generators to arbitrary ordered compact words
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

def StableAction (T : Theory) (D : ℕ → Module.End ℂ T.U.smooth) : Prop :=
  ∀ V (h : Test), HasCompactSupport h →
    ∀ᶠ n in atTop, D n * T.field V h = T.field (T.par V) h * D n

def GraphNull (T : Theory) (x : ℕ → T.U.smooth) : Prop :=
  ∀ k, Tendsto (fun n => ‖(T.U.energy k (x n) : T.H)‖) atTop (𝓝 0)

def VacuumCriterion : Prop :=
  ∀ {T : Theory}, VacuumBalance.Core T → ∀ D, StableAction T D → ∀ z : ℕ → ℂ,
    (GraphNull T (fun n => z n • D n T.Ω) ↔
      ∀ v ∈ T.localVectors, GraphNull T (fun n => z n • D n v))

def Ordered : Prop :=
  ∀ {T : Theory}, ∀ D, StableAction T D →
    ∀ l : List (T.L × Test), (∀ a ∈ l, HasCompactSupport a.2) →
      ∀ᶠ n in atTop, D n * (l.map fun a => T.field a.1 a.2).prod =
        (l.map fun a => T.field (T.par a.1) a.2).prod * D n

#print axioms WeakWard.StableAction
#print axioms WeakWard.GraphNull
#print axioms WeakWard.VacuumCriterion
#print axioms WeakWard.Ordered
end WeakWard
