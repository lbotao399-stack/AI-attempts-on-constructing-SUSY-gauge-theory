import ChargeLimit.FreeGramPower
import ChargeLimit.FreeGramCompare
import ChargeLimit.StageGrid

/-! Use the same two-index grid and the same signed functional as in the construction. The extra columns normalize only the clover insertions. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

structure Flow where
  grid : Grid
  base : ℝ
  Z : Stage → Normalizer
  slot : Stage → ℂ
  dual : Stage → ℂ

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

def Flow.M (F : Flow) (x : Stage) := F.base / F.grid.a x

def Flow.measured (F : Flow) (g : Test) (x : Stage) : Table :=
  table (F.grid.N x) (F.grid.a x) (F.grid.β x) F.grid.c (F.Z x) g

def Flow.value (F : Flow) (g : Test) (α : Fin 4) (x : Stage) :=
  test (F.measured g x) (unitSpin α) (unitSpin α)

def Flow.rawPair (F : Flow) (g : Test) (α : Fin 4) (x : Stage) :=
  unnormalized (F.grid.N x) (F.grid.a x) (F.grid.β x) F.grid.c (F.slot x) (F.dual x) g α

def Flow.left (F : Flow) (α : Fin 4) (x : Stage) :=
  coeff (F.grid.a x) (F.dual x) (scaleT (side α) (F.Z x))

def Flow.right (F : Flow) (α : Fin 4) (x : Stage) :=
  coeff (F.grid.a x) (F.slot x) (scaleT (!side α) (F.Z x))

structure Flow.Valid (F : Flow) (x : Stage) : Prop where
  ratio : 0 < F.M x
  equiv : Equivariant (F.Z x)
  direct : F.slot x ≠ 0
  mirror : F.dual x ≠ 0

lemma Flow.Valid.value_eq (h : F.Valid x) (hc : IsCutoff F.grid.c) (g : Test) (α : Fin 4) :
    F.value g α x = F.left α x * F.right α x * F.rawPair g α x :=
  compare_eq _ _ _ hc h.equiv h.direct h.mirror _ _

structure Columns (F : Flow) (δ : ℝ) : Prop where
  cutoff : IsCutoff F.grid.c
  valid : ∀ᶠ x in nested, F.Valid x
  bound : ∀ᶠ i in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ∀ α, ‖F.left α (i,j)‖ ≤ C * size (F.M (i,j)) δ ∧
      ‖F.right α (i,j)‖ ≤ C * size (F.M (i,j)) δ

end ChargeLimit.FreeGram
