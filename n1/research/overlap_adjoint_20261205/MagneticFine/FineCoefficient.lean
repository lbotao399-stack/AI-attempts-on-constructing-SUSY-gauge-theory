import FineColumns

/-!
# The ordered original polynomial, centered auxiliary and contact for arbitrary magnetic words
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
def magneticGaussian (A : Config n) := gaussian (charge * magneticOverlap A)

def magneticSource (A : Config n) : Ket (Slot n) := Occupied.chart n (magneticGaussian A)

theorem magnetic_shift (A : Config n) :
    magneticSource A = times (auxiliary n) ((magneticGaussian A).comp tilt) := rfl

theorem magnetic_contact (A : Config n) :
    times (contact n) (magneticSource A) = (magneticGaussian A).comp tilt := by
  rw [magnetic_shift,times_mul,auxiliary_cancel,times_one]

theorem magnetic_ordered_contact (A : Config n) {k : ℕ} (z : Fin k → Test (Slot n)) :
    magneticSource A (sourceAction (contact n) (blade z)) =
      (-Complex.I)^k * orderedWord (slotCount n) k (orderedMatrix (charge * magneticOverlap A))
        (orderRows z) := by
  change times (contact n) (magneticSource A) (blade z) = _
  rw [magnetic_contact,LinearMap.comp_apply,tilt_blade,map_smul,smul_eq_mul,
    magneticGaussian,gaussian_blade]

include e in
theorem magnetic_joint (A : Config n) {k : ℕ} (z : Fin k → Test (Slot n)) :
    magneticSource A (blade z) = (-Complex.I)^k *
      jointRead 0 (List.ofFn z) (magneticGaussian A) (gaussian (-charge)) := by
  rw [magnetic_shift,center_aux e]
  exact left_shift auxiliary_shear _ z

include e h in
theorem periodic_ordered {k : ℕ} (z : Fin k → Test (Slot n)) :
    orderedWord (slotCount n) k (orderedMatrix (charge * magneticOverlap A)) (orderRows z) =
      Complex.I^k * ⟪plusKet n,fineWord fineColumn (List.ofFn z) (fineKet A)⟫_ℂ := by
  obtain ⟨W,t⟩ := vacuum_exists e
  rw [matched_inner t (reference_match e t) (match_list (match_column t) _ (fine_match e h t)),
    ←raw_ordered e,gaussian_blade]

include e h in
theorem periodic_centered {k : ℕ} (z : Fin k → Test (Slot n)) :
    ⟪plusKet n,fineWord fineX (List.ofFn z) (fineKet A)⟫_ℂ = magneticSource A (blade z) := by
  obtain ⟨W,t⟩ := vacuum_exists e
  rw [matched_inner t (reference_match e t) (match_list (match_X t) _ (fine_match e h t)),
    ←phi_ordered e]
  rfl

include e h in
theorem periodic_auxiliary {k : ℕ} (z : Fin k → Test (Slot n)) :
    jointRead 0 (List.ofFn z) (magneticGaussian A) (gaussian (-charge)) =
      Complex.I^k * ⟪plusKet n,fineWord fineX (List.ofFn z) (fineKet A)⟫_ℂ := by
  rw [periodic_centered e h,magnetic_joint e,←mul_assoc,←mul_pow,mul_neg,
    Complex.I_mul_I,neg_neg,one_pow,one_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.magnetic_shift
#print axioms XuGap.MagneticGrid.magnetic_contact
#print axioms XuGap.MagneticGrid.magnetic_ordered_contact
#print axioms XuGap.MagneticGrid.magnetic_joint
#print axioms XuGap.MagneticGrid.periodic_ordered
#print axioms XuGap.MagneticGrid.periodic_centered
#print axioms XuGap.MagneticGrid.periodic_auxiliary
