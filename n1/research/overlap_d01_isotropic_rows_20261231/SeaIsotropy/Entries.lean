import SeaLocal.Result

/-! Weyl signs and coordinate matrix elements in the original slot order. -/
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

theorem coordinate_entry (A : Op n) (j k : Slot n) :
    pairing A (unitRow j) (unitRow k) = A j k := by
  simp [pairing,unitRow,dotProduct,Matrix.mulVec,Matrix.one_apply]

theorem chir_as_diag :
    (chir : Op n) = Matrix.diagonal (fun j : Slot n => (signSpin j.2.1 : ℂ)) := by
  ext ⟨x,i,a⟩ ⟨y,k,b⟩
  by_cases e : x = y <;> by_cases d : i = k <;> by_cases h : a = b <;>
    simp [chir,liftSpin,spin_entry,Matrix.diagonal_apply,e,d,h]

theorem signed_entry (hc : star A = chir * A * chir) (j k : Slot n) :
    star (A k j) = (signSpin j.2.1 : ℂ) * A j k * (signSpin k.2.1 : ℂ) := by
  have h := congrArg (fun C : Op n => C j k) hc
  simpa only [Matrix.star_apply,chir_as_diag,Matrix.mul_diagonal,Matrix.diagonal_mul] using h

theorem opposite_entry (hc : star A = chir * A * chir)
    {j k : Slot n} (hd : signSpin j.2.1 ≠ signSpin k.2.1) :
    A j k + star (A k j) = 0 := by
  rw [signed_entry hc]
  unfold signSpin at hd ⊢
  split <;> split <;> simp_all

#print axioms XuGap.SeaIsotropy.coordinate_entry
#print axioms XuGap.SeaIsotropy.chir_as_diag
#print axioms XuGap.SeaIsotropy.signed_entry
#print axioms XuGap.SeaIsotropy.opposite_entry

end XuGap.SeaIsotropy
