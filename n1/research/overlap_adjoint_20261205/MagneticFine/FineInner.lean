import FineMatch

/-!
# Isometry of all matched states including both donor-normalized filled vectors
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
include t in
theorem vacuum_pairing (a : ParticleMatch V f W) :
    ⟪vacuum n,f⟫_ℂ = fockForm V W := by
  induction a with
  | empty => rw [inner_self_eq_norm_sq_to_K,vacuum_norm,t.norm]; simp
  | zero => rw [inner_zero_right,map_zero]
  | add a b ia ib => rw [inner_add_right,map_add,ia,ib]
  | smul c a ih => rw [inner_smul_right,map_smul,ih];rfl
  | birth u a ih =>
    rw [←erase_adjoint,vacuum_erase,inner_zero_left]
    rw [show create n (flatten n u) = create n (conjugated (conjugated (flatten n u))) from by rw [conjugated_twice]]
    rw [←particle_adjoint,t.vacuum,←fock_conj _ (0 : Ket (Slot n)),map_zero,map_zero]

include t in
theorem matched_inner (a : ParticleMatch V f W) (b : ParticleMatch V g Y) :
    ⟪f,g⟫_ℂ = fockForm W Y := by
  induction a generalizing g Y with
  | empty => exact vacuum_pairing t b
  | zero => rw [inner_zero_left,←fock_conj Y,map_zero,map_zero]
  | add a c ia ic =>
    rw [inner_add_left,←fock_conj Y,map_add,map_add,fock_conj,fock_conj,ia b,ic b]
  | smul c a ih =>
    rw [inner_smul_left,←fock_conj Y,map_smul,smul_eq_mul,map_mul,fock_conj,ih b]
  | birth u a ih =>
    rw [insert_adjoint,creation_adjoint]
    exact ih (ParticleMatch.erase t b u)

include e h in
theorem periodic_pfaffian :
    ⟪plusKet n,fineKet A⟫_ℂ =
      pfaffianOrdered (slotCount n) (orderedMatrix (charge * magneticOverlap A)) := by
  obtain ⟨W,t⟩ := vacuum_exists e
  rw [matched_inner t (reference_match e t) (fine_match e h t),reference_bra e,gaussian_empty]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.vacuum_pairing
#print axioms XuGap.MagneticGrid.matched_inner
#print axioms XuGap.MagneticGrid.periodic_pfaffian
