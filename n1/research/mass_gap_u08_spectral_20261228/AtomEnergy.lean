import XuGap.CenteredGain
import XuGap.AtomCharge
import XuGap.SpectralBessel

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Exact row energies with the physical charge and full contact
-/

theorem row_scale_right {I : Type} [Fintype I]
    (x : Test I) (A : Matrix I I ℂ) (b : ℂ) : x ᵥ* (b • A) = b • (x ᵥ* A) := by
  funext i
  exact dotProduct_smul b x (fun j => A j i)

variable {n : ℕ}

theorem charge_gram (B : Op n) :
    (B * (-charge)) * star (B * (-charge)) = B * star B := by
  rw [star_mul,star_neg,charge_adjoint,neg_neg,← mul_assoc,mul_assoc B,
    charge_inverse,mul_one]

variable [NeZero n] {U : Config n} {β s : ℝ}

theorem line_gram (ha : gaugeDensity β U ≠ 0) (hs : 0 < s) :
    lineAtom U s * star (lineAtom U s) = (s:ℂ)⁻¹ • atom U s - atom U s := by
  rw [lineAtom,charge_gram,centered_gram ha hs.ne']

theorem contact_gram (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    contactAtom U s * star (contactAtom U s) = atom U s := by
  rw [contactAtom,charge_gram,atom_adjoint ha,(atom_fibre ha s).sq]

theorem contact_power (ha : gaugeDensity β U ≠ 0) (s : ℝ) (x : Test (Slot n)) :
    rowPower (x ᵥ* contactAtom U s) = rowPower (x ᵥ* atom U s) := by
  apply Complex.ofReal_injective
  rw [row_gram,contact_gram ha,rowPower_inner,row_atom_pair ha]

theorem line_power (ha : gaugeDensity β U ≠ 0) (hs : 0 < s) (x : Test (Slot n)) :
    rowPower (x ᵥ* lineAtom U s) = s⁻¹ * rowPower (x ᵥ* atom U s) -
      rowPower (x ᵥ* atom U s) := by
  apply Complex.ofReal_injective
  rw [row_gram,line_gram ha hs,Matrix.vecMul_sub,row_scale_right,rowMetric_sub,
    rowMetric_smul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,
    rowPower_inner,row_atom_pair ha]

theorem contact_length (ha : gaugeDensity β U ≠ 0) (s : ℝ) (x : Test (Slot n)) :
    rowLength (x ᵥ* contactAtom U s) = rowLength (x ᵥ* atom U s) := by
  rw [rowLength,contact_power ha,rowLength]

theorem line_length (ha : gaugeDensity β U ≠ 0) (hs : 0 < s) (x : Test (Slot n)) :
    Real.sqrt s * rowLength (x ᵥ* lineAtom U s) ≤ rowLength (x ᵥ* atom U s) := by
  apply le_of_sq_le_sq _ (rowLength_nn _)
  rw [mul_pow,Real.sq_sqrt hs.le,rowLength_sq,rowLength_sq,line_power ha hs,
    mul_sub,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  exact sub_le_self _ (mul_nonneg hs.le (rowPower_nn _))

theorem unit_height_kills (ha : gaugeDensity β U ≠ 0) (x : Test (Slot n)) :
    rowPower (x ᵥ* lineAtom U 1) = 0 := by
  rw [line_power ha one_pos,inv_one,one_mul,sub_self]

#print axioms XuGap.OriginalMeasure.Occupied.row_scale_right
#print axioms XuGap.OriginalMeasure.Occupied.charge_gram
#print axioms XuGap.OriginalMeasure.Occupied.line_gram
#print axioms XuGap.OriginalMeasure.Occupied.contact_gram
#print axioms XuGap.OriginalMeasure.Occupied.contact_power
#print axioms XuGap.OriginalMeasure.Occupied.line_power
#print axioms XuGap.OriginalMeasure.Occupied.contact_length
#print axioms XuGap.OriginalMeasure.Occupied.line_length
#print axioms XuGap.OriginalMeasure.Occupied.unit_height_kills

end XuGap.OriginalMeasure.Occupied
