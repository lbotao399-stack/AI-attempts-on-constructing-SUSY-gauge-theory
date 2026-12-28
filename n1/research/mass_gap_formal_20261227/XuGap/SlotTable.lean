import XuGap.TensorSlots

/-!
# Wilson coefficients on a finite-dimensional input space

The input labels for the two current slots lie in a finite coordinate
space. The output is an unrestricted point field.
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure SlotTable (E V : Type) (m : ℕ) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup V] [Module ℂ V] where
  n : ℕ
  c : Fin n → ℝ → ℂ
  op : Fin n → ℂ × E →ₗ[ℂ] SlotPairing m V

variable (O : SlotTable E V m) (p : V →ₗ[ℂ] SlotSpace m)

def SlotTable.extend : WilsonTable E V where
  n := O.n
  c := O.c
  op j :=
    { toFun d := (((O.op j d).comp p).flip.comp p).flip
      map_add' a b := by
        ext v w
        simp
      map_smul' a b := by
        ext v w
        simp }

theorem SlotTable.extend_apply (j : Fin O.n) (d : ℂ × E) (v w : V) :
    (O.extend p).op j d v w = O.op j d (p v) (p w) := rfl

#print axioms XuGap.SlotTable.extend_apply

end XuGap
