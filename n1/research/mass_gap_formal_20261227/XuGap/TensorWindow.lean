import XuGap.TensorDiagonal
import XuGap.TensorSlots

/-!
# Choosing a finite list of complete tensor summands

The list names components in the same basis that supplies the physical
field action. The choice of copies is otherwise unrestricted.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {B₀ : TensorBasis V} {m : ℕ}

structure TensorWindow (B₀ : TensorBasis V) (m : ℕ) where
  keep : B₀.L.copy → Prop
  labels : Fin m ↪ B₀.L.indices
  full : ∀ j, keep j.1 ↔ j ∈ range labels

variable (A : TensorWindow B₀ m)

def TensorWindow.read : V →ₗ[ℂ] SlotSpace m :=
  LinearMap.pi fun i => B₀.basis.coord (A.labels i)

def TensorWindow.restore : SlotSpace m →ₗ[ℂ] V :=
  (Pi.basisFun ℂ (Fin m)).constr ℂ fun i => B₀.basis (A.labels i)

def TensorWindow.mask (k : B₀.L.copy) : ℂ := if A.keep k then 1 else 0

theorem TensorWindow.restore_unit (i : Fin m) :
    A.restore (Pi.basisFun ℂ _ i) = B₀.basis (A.labels i) :=
  Basis.constr_basis _ _ _ _

theorem TensorWindow.read_label (i : Fin m) :
    A.read (B₀.basis (A.labels i)) = Pi.basisFun ℂ _ i := by
  ext j
  change B₀.basis.coord (A.labels j) _ = _
  rw [Basis.coord_apply,Basis.repr_self_apply,Pi.basisFun_apply,Pi.single_apply]
  simp [eq_comm]

theorem TensorWindow.read_restore (x : SlotSpace m) : A.read (A.restore x) = x := by
  suffices A.read.comp A.restore = LinearMap.id from LinearMap.congr_fun this x
  apply (Pi.basisFun ℂ (Fin m)).ext
  intro i
  rw [LinearMap.comp_apply,A.restore_unit,A.read_label,LinearMap.id_apply]

theorem TensorWindow.restore_read (v : V) :
    A.restore (A.read v) = B₀.central A.mask v := by
  suffices A.restore.comp A.read = B₀.central A.mask from LinearMap.congr_fun this v
  apply B₀.basis.ext
  intro j
  rw [LinearMap.comp_apply,B₀.central_basis,mask]
  by_cases h : A.keep j.1
  · rw [if_pos h,one_smul]
    obtain ⟨i,rfl⟩ := (A.full j).mp h
    rw [A.read_label,A.restore_unit]
  have k : A.read (B₀.basis j) = 0 := by
    ext i
    change B₀.basis.coord (A.labels i) _ = 0
    have e : A.labels i ≠ j := fun h' => h ((A.full j).mpr ⟨i,h'⟩)
    simp [Basis.coord_apply,Basis.repr_self_apply,e,Ne.symm e]
  rw [if_neg h,zero_smul,k,map_zero]

#print axioms XuGap.TensorWindow.restore_unit
#print axioms XuGap.TensorWindow.read_label
#print axioms XuGap.TensorWindow.read_restore
#print axioms XuGap.TensorWindow.restore_read

end XuGap
