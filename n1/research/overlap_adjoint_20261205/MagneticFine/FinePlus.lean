import FineMetric
import XuGap.ChiralSplit

/-!
# Equality of the two reference spaces and of the literal occupied projection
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
theorem occupied_mem (p : Quaternionic P) :
    u ∈ occupied P ↔ P *ᵥ (flatten n u) = flatten n u := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [flatten_onFields,Matrix.mulVec_mulVec,p.sq]
  intro t
  exact ⟨u,(flatten n).injective t⟩

theorem plus_component (u : Fields n) (i : Slot n) :
    (posChir n *ᵥ flatten n u) i = (1/2:ℂ) * (1 + spinGrade i.2.1) * flatten n u i := by
  have t := unit_chir i
  rw [unitRow,Matrix.single_one_vecMul] at t
  rw [posChir,XuGap.OriginalMeasure.Occupied.upper,Matrix.smul_mulVec_assoc,Matrix.add_mulVec,
    Matrix.one_mulVec,Pi.smul_apply,Pi.add_apply,Matrix.mulVec,t,smul_dotProduct,
    single_dotProduct,one_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem plus_occupied (n : ℕ) : physicalPlus n = occupied (posChir n) := by
  ext u
  rw [physicalPlus_iff,occupied_mem pos_quat]
  constructor
  · intro b
    funext i
    obtain ⟨x,s,j⟩ := i
    rw [plus_component]
    change (1/2:ℂ) * (1 + spinGrade s) * u x j s = u x j s
    fin_cases s <;> norm_num [spinGrade,gradingSpin]
    · exact (b x j).1.symm
    · exact (b x j).2.symm
  intro b x j
  constructor
  · have t := (congrFun b (x,2,j)).symm
    rw [plus_component] at t
    change u x j 2 = _
    simpa [spinGrade,gradingSpin] using t
  · have t := (congrFun b (x,3,j)).symm
    rw [plus_component] at t
    change u x j 3 = _
    simpa [spinGrade,gradingSpin] using t

variable [NeZero n]

theorem fine_projection (h : twistedGauge β A ≠ 0) : Quaternionic (fineOccupied (seam A) 1) :=
  upper_projector _ (magnetic_sign_laws h).1 (magnetic_sign_laws h).2 (magnetic_fixed_sign h)

theorem fine_blocks (A : Config n) :
    fineOccupied (seam A) 1 = negChir n + chir * magneticOverlap A := by
  simp only [fineOccupied,negChir,posChir,magneticOverlap,XuGap.OriginalMeasure.Occupied.upper,Algebra.mul_smul_comm,
    mul_add,mul_one,← mul_assoc,chir_sq,one_mul]
  module

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.occupied_mem
#print axioms XuGap.MagneticGrid.plus_component
#print axioms XuGap.MagneticGrid.plus_occupied
#print axioms XuGap.MagneticGrid.fine_projection
#print axioms XuGap.MagneticGrid.fine_blocks
