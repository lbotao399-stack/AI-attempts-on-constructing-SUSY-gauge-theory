import FineForm
import XuGap.ChiralPartners
import XuGap.RowAdjoint

/-!
# Physical one-particle coordinates and the partner order on both representations
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate Matrix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op SU2 Mat2 advance fundamental plaquette
  adjColor collar plaquetteWeight gammaSpin gradingSpin chir liftSpin polarity slack charge spinJ orderedMatrix orderedWord pfaffianOrdered slotCount)
open XuGap.ActualU1GaugeAdmissionU01 (plaquetteGroup plaquette_group_matrix collar_chord_lt)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL
  adjoint_unitaryR)
variable {n : ℕ} {β : ℝ} {A : Config n}
open XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
variable {P : Op n} {V : Ket (Slot n)} {m : ℕ}
variable {l b r : List (Fields n)} {u : Fields n}
theorem flatten_conjugate (u v : Fields n) :
    flatten n v ⬝ᵥ conjugated (flatten n u) = ⟪u,v⟫_ℂ := by
  rw [flatten_inner,dotProduct_comm]
  rfl

theorem flatten_partner (u : Fields n) :
    flatten n (gridJ physicalJ u) = XuGap.OriginalMeasure.Occupied.partner (flatten n u) := by
  rw [spin_action,← Matrix.vecMul_transpose,spin_transpose,Matrix.vecMul_neg,neg_neg]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flatten_conjugate
#print axioms XuGap.MagneticGrid.flatten_partner
