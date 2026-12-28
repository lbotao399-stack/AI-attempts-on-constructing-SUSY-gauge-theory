import XuGap.PhysicalResolution
import XuGap.EquationDeletions

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The exact inverse on one positive full singular-height eigenspace

The centered kernel subtracts precisely that projection before the
inverse charge. No global inverse of D is used.
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β s : ℝ}

def inverseAtom (U : Config n) (s : ℝ) : Op n :=
  (s:ℂ)⁻¹ • (atom U s * star (overlap U))

def centeredAtom (U : Config n) (s : ℝ) : Op n :=
  inverseAtom U s - atom U s

def lineAtom (U : Config n) (s : ℝ) : Op n :=
  centeredAtom U s * (-charge)

theorem inverse_exact (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) :
    inverseAtom U s * overlap U = atom U s := by
  rw [inverseAtom,Algebra.smul_mul_assoc,mul_assoc,singular_left ha,(atom_fibre ha s).left,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hs)]

theorem exact_inverse (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) :
    overlap U * inverseAtom U s = atom U s := by
  rw [inverseAtom,Algebra.mul_smul_comm,← mul_assoc,← atom_overlap ha,mul_assoc,
    singular_right ha,(atom_fibre ha s).left,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hs)]

theorem project_inverse (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    atom U s * inverseAtom U s = inverseAtom U s := by
  rw [inverseAtom,Algebra.mul_smul_comm,← mul_assoc,(atom_fibre ha s).sq]

theorem inverse_project (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    inverseAtom U s * atom U s = inverseAtom U s := by
  rw [inverseAtom,Algebra.smul_mul_assoc,mul_assoc,← atom_star_overlap ha,← mul_assoc,
    (atom_fibre ha s).sq]

theorem project_line (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    atom U s * lineAtom U s = lineAtom U s := by
  rw [lineAtom,centeredAtom,← mul_assoc,mul_sub,project_inverse ha,(atom_fibre ha s).sq]

theorem atom_kernel (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) :
    inverseAtom U s * ((1-overlap U) * (-charge)) = lineAtom U s := by
  rw [← mul_assoc,mul_sub,mul_one,inverse_exact ha hs,lineAtom,centeredAtom]

theorem delete_atom (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) (x : Test (Slot n)) :
    Deletes (centeredSource U) (x ᵥ* atom U s) (x ᵥ* lineAtom U s) := by
  have h := dx_deletion ha (x ᵥ* inverseAtom U s)
  rwa [Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,inverse_exact ha hs,atom_kernel ha hs] at h

theorem delete_atom_word (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0)
    (x : Test (Slot n)) (l : List (Test (Slot n))) :
    centeredSource U (letters ((x ᵥ* atom U s)::l)) = ∑ i : Fin l.length,
      (-1:ℂ)^i.val * ((x ᵥ* lineAtom U s) ⬝ᵥ l.get i) *
      centeredSource U (letters (l.eraseIdx i.val)) :=
  (delete_atom ha hs x).ordered l

#print axioms XuGap.OriginalMeasure.Occupied.inverse_exact
#print axioms XuGap.OriginalMeasure.Occupied.exact_inverse
#print axioms XuGap.OriginalMeasure.Occupied.project_inverse
#print axioms XuGap.OriginalMeasure.Occupied.inverse_project
#print axioms XuGap.OriginalMeasure.Occupied.project_line
#print axioms XuGap.OriginalMeasure.Occupied.atom_kernel
#print axioms XuGap.OriginalMeasure.Occupied.delete_atom
#print axioms XuGap.OriginalMeasure.Occupied.delete_atom_word

end XuGap.OriginalMeasure.Occupied
