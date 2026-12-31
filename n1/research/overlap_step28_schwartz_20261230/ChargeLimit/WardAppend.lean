import ChargeLimit.WardProfile

/-! Extend an ordered word by one label and evaluate the
coordinate map on a tuple of sites. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
variable {J : Current N}
open Ordered Filter
open scoped SchwartzMap Topology
variable {a : ℝ} {g : 𝓢(Points (k+1),ℂ)} {L : Regulators}

def append {α : Type} (l : Fin k → α) (b : α) : Fin (k+1) → α := Fin.snoc l b

@[simp] lemma earlier {α : Type} (l : Fin k → α) (b : α) (i : Fin k) :
    append l b i.castSucc = l i := by simp [append]

@[simp] lemma final {α : Type} (l : Fin k → α) (b : α) :
    append l b (Fin.last k) = b := by simp [append]

def sample (a : ℝ) (x : Fin k → Lattice N) : Points k := fun i => position a (x i)

end ChargeLimit.LatticeWard
