import Step08LiteralCellGeometryKernel
import Step08UnsignedCoisometry
namespace LiteralCellGeometry
open Matrix Complex
noncomputable section
variable {N : ℕ+}

/-- Exact literal Transport.cellTransport summation shape with arbitrary color
transport attached to each actual cell coordinate (the author supplies adjoint transport). -/
def summedCellTransport (T : Lattice N → (Fin 4 → Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (x : Lattice N) (y : Lattice (N*3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ d : Fin 4 → Fin 3, if y=cellSite x d then (1/9:ℂ) • T x d else 0

def ownedColorTransport (T : Lattice N → (Fin 4 → Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (y : Lattice (N*3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  T (literalCellOwner (N:=N) y) (literalCellOffset (N:=N) y)

theorem summedCellTransport_owned
    (T : Lattice N → (Fin 4 → Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (x : Lattice N) (y : Lattice (N*3)) :
    summedCellTransport T x y =
      if literalCellOwner (N:=N) y=x then (1/9:ℂ) • ownedColorTransport T y else 0 := by
  classical
  by_cases h : literalCellOwner (N:=N) y=x
  · subst x
    rw [if_pos rfl]
    unfold summedCellTransport
    rw [Finset.sum_eq_single (literalCellOffset (N:=N) y)]
    · simp only [if_pos (literalCellOwner_offset (N:=N) y).symm,ownedColorTransport]
    · intro d _ hd
      rw [if_neg]
      intro e
      have hh := congrArg (literalCellOffset (N:=N)) e
      rw [(literalCell_owner_cellSite (N:=N) _ _).2] at hh
      exact hd hh.symm
    · simp
  · rw [if_neg h]
    unfold summedCellTransport
    apply Finset.sum_eq_zero
    intro d _
    rw [if_neg]
    intro e
    have hh := congrArg (literalCellOwner (N:=N)) e
    rw [(literalCell_owner_cellSite (N:=N) _ _).1] at hh
    exact h hh

/-- Exact literal spin identity times the summed cell transport. -/
def summedBlockRow (T : Lattice N → (Fin 4 → Fin 3) → Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Lattice N × Fin 4 × Fin 3) (Lattice (N*3) × Fin 4 × Fin 3) ℂ :=
  fun p q => (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
    summedCellTransport T p.1 q.1 p.2.2 q.2.2

theorem summedBlockRow_owned
    (T : Lattice N → (Fin 4 → Fin 3) → Matrix (Fin 3) (Fin 3) ℂ) :
    summedBlockRow T=Paper.ownedUnsignedRow (literalCellOwner (N:=N)) (ownedColorTransport T) := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  simp only [summedBlockRow, summedCellTransport_owned,Paper.ownedUnsignedRow]
  by_cases h : literalCellOwner (N:=N) y=x
  · by_cases hs : s=t <;> simp [h,hs,Matrix.one_apply]
  · simp [h]

/-- Actual literal summation shape is a coisometry as soon as each actual
color transport is unitary, with no field or cutoff assumptions. -/
theorem summedBlockRow_coisometry
    (T : Lattice N → (Fin 4 → Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (hT : ∀ x d, T x d*(T x d)ᴴ=1) :
    summedBlockRow T * (summedBlockRow T)ᴴ=1 := by
  rw [summedBlockRow_owned]
  apply Paper.unsigned_owned_coisometry
  · intro y
    exact hT _ _
  · exact literalOwnedCell_card (N:=N)

/-- Exact same-cell Gram of the literal summation, with factor 1/81. -/
theorem summedBlockRow_gram
    (T : Lattice N → (Fin 4 → Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (p q : Lattice (N*3) × Fin 4 × Fin 3) :
    ((summedBlockRow T)ᴴ * summedBlockRow T) p q =
      if literalCellOwner (N:=N) p.1=literalCellOwner (N:=N) q.1 ∧ p.2.1=q.2.1 then
        (1/81:ℂ)*((ownedColorTransport T p.1)ᴴ*ownedColorTransport T q.1) p.2.2 q.2.2 else 0 := by
  rw [summedBlockRow_owned]
  exact Paper.owned_unsigned_gram _ _ _ _

#print axioms summedBlockRow_gram
#print axioms summedCellTransport_owned
#print axioms summedBlockRow_owned
#print axioms summedBlockRow_coisometry
end
end LiteralCellGeometry
