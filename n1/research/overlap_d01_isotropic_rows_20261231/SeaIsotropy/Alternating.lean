import SeaIsotropy.Entries
import SeaIsotropy.Partner

/-! Eliminate the last within-label off-diagonal entries by the actual alternating two-form. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
variable {n : ℕ} {A : Op n}

theorem same_entry [NeZero n] (hC : Aᵀ * ActualFiniteSU2OverlapU01.charge =
    ActualFiniteSU2OverlapU01.charge * A)
    {j k : Slot n} (p : (j.1,j.2.2) = (k.1,k.2.2)) (h : j ≠ k)
    (e : signSpin j.2.1 = signSpin k.2.1) : A j k = 0 := by
  obtain ⟨nz,rest⟩ := charge_column e p h
  have skew := congrArg (fun C : Op n => C j j) (skew_matrix hC)
  simp only [Matrix.transpose_apply,Matrix.neg_apply,Matrix.mul_neg] at skew
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
    (fun l _ hne => by rw [rest l hne,mul_zero])] at skew
  apply (mul_eq_zero.mp (show A j k * charge k j = 0 from by
    linear_combination (-1 / 2 : ℂ) * skew)).resolve_right nz

variable [NeZero n] {U : Config n} {β t : ℝ}

theorem local_cancel (a : Active β U t)
    {j k : Slot n} (p : (j.1,j.2.2) = (k.1,k.2.2)) (h : j ≠ k) :
    pairing (center U t) (unitRow j) (unitRow k) +
      star (pairing (center U t) (unitRow k) (unitRow j)) = 0 := by
  rw [coordinate_entry,coordinate_entry]
  by_cases e : signSpin j.2.1 = signSpin k.2.1
  · rw [same_entry (center_charge a) p h e,
      same_entry (center_charge a) p.symm (Ne.symm h) e.symm,star_zero,zero_add]
  · exact opposite_entry (center_chir a) e

#print axioms XuGap.SeaIsotropy.same_entry
#print axioms XuGap.SeaIsotropy.local_cancel

end XuGap.SeaIsotropy
