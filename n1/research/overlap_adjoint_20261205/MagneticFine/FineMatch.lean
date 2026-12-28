import FineDonor

/-!
# The same CAR actions in the occupation basis and in the exterior source model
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
variable [NeZero n] (e : Even n) (h : twistedGauge β A ≠ 0) (t : EmptyState V)
variable {f g : State n} {W Y : Ket (Slot n)}
inductive ParticleMatch (V : Ket (Slot n)) : State n → Ket (Slot n) → Prop
  | empty : ParticleMatch V (vacuum n) V
  | zero : ParticleMatch V 0 0
  | add {f g W Y} : ParticleMatch V f W → ParticleMatch V g Y → ParticleMatch V (f+g) (W+Y)
  | smul (c : ℂ) {f W} : ParticleMatch V f W → ParticleMatch V (c • f) (c • W)
  | birth (u : Fields n) {f W} : ParticleMatch V f W →
      ParticleMatch V (insertField u f) (create n (flatten n u) W)

omit [NeZero n] in
theorem ParticleMatch.sub (a : ParticleMatch V f W) (b : ParticleMatch V g Y) :
    ParticleMatch V (f-g) (W-Y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using a.add (b.smul (-1))

include t in
theorem ParticleMatch.erase (a : ParticleMatch V f W) (u : Fields n) :
    ParticleMatch V (eraseField u f) (destroy n (conjugated (flatten n u)) W) := by
  induction a with
  | empty => rw [vacuum_erase,t.vacuum]; exact .zero
  | zero => rw [map_zero,map_zero];exact .zero
  | add a b ia ib => rw [map_add,map_add];exact ia.add ib
  | smul c a ih => rw [map_smul,map_smul];exact ih.smul c
  | birth v a ih =>
    rw [erase_insert,take_give,flatten_conjugate]
    exact (a.smul _).sub (ih.birth v)

omit [NeZero n] in
theorem filled_match (V : Ket (Slot n)) (l : List (Fields n)) :
    ParticleMatch V (filled l) (originals l V) := by
  induction l with
  | nil => exact .empty
  | cons u l ih => exact ih.birth u

include e h t in
theorem fine_match :
    ParticleMatch V (fineKet A) (gaussian (charge * magneticOverlap A)) := by
  obtain ⟨_,z,b⟩ := fine_choice A
  rw [b,←magnetic_packed e h t z]
  exact filled_match V _

include e t in
theorem reference_match :
    ParticleMatch V (plusKet n) (Occupied.reference n) := by
  obtain ⟨_,z,b⟩ := plus_choice n
  rw [b,←plus_packed e t z]
  exact filled_match V _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.ParticleMatch.sub
#print axioms XuGap.MagneticGrid.ParticleMatch.erase
#print axioms XuGap.MagneticGrid.filled_match
#print axioms XuGap.MagneticGrid.fine_match
#print axioms XuGap.MagneticGrid.reference_match
