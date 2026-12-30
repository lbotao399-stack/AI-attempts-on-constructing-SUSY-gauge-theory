import FixfRescale

/-!
# Recover the full native three-part frame law, including exact intertwiners
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {T : Theory} {M : LatticeDag.RingSplit.Free} {N : ℕ} {F : Frame M T}

theorem native_of_columns (h : LabelRotations T) (f : FreeFacts M)
    (a : ∀ N g, RotColumns h F N g) (b : ChargeColumns F) : (safe F).Free3 := by
  have r : RotLimit F := rot_of_columns h a
  exact ⟨safe_nonzero F,r,limit_of_charge (safe_columns f b),exact_rotations h r⟩

theorem columns_of_native (h : LabelRotations T) (a : F.Free3) :
    (∀ N g, RotColumns h F N g) ∧ ChargeColumns F :=
  ⟨columns_of_rot h (F := F) a.rot,charge_of_limit (F := F) a.δb⟩

theorem full_of_columns (h : LabelRotations T) (f : FreeFacts M)
    (a : ∀ N g, RotColumns h F N g) (b : ChargeColumns F) (v : F.Sizes) (w : F.Shell) :
    ∃ E : Frame M T, E.Free3 ∧ E.Sizes ∧ E.Shell :=
  ⟨safe F,native_of_columns h f a b,⟨v.r_pos,v.top,v.up,v.down⟩,w⟩

#print axioms FrameRotation.native_of_columns
#print axioms FrameRotation.columns_of_native
#print axioms FrameRotation.full_of_columns
end FrameRotation
