import FineInner

/-!
# The uncentered, centered and adjoint columns and every ordered word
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
def particleAt (u : Test (Slot n)) :=
  insertField ((flatten n).symm u)

def holeAt (u : Test (Slot n)) :=
  eraseField ((flatten n).symm (conjugated u))

def fineX (u : Test (Slot n)) : Module.End ℂ (State n) :=
  holeAt (u ᵥ* negChir n) + particleAt (u ᵥ* posJ n)

def fineY (u : Test (Slot n)) : Module.End ℂ (State n) :=
  particleAt (u ᵥ* negChir n) + holeAt (u ᵥ* posJ n)

def fineColumn (u : Test (Slot n)) : Module.End ℂ (State n) :=
  fineX u + fineY (u ᵥ* charge)

omit [NeZero n] in
theorem ParticleMatch.createAt (a : ParticleMatch V f W) (u : Test (Slot n)) :
    ParticleMatch V (particleAt u f) (create n u W) := by
  have q := a.birth ((flatten n).symm u)
  rwa [LinearEquiv.apply_symm_apply] at q

include t in
theorem ParticleMatch.eraseAt (a : ParticleMatch V f W) (u : Test (Slot n)) :
    ParticleMatch V (holeAt u f) (destroy n u W) := by
  have q := ParticleMatch.erase t a ((flatten n).symm (conjugated u))
  rwa [LinearEquiv.apply_symm_apply,conjugated_twice] at q

include t in
theorem match_X (a : ParticleMatch V f W) (u : Test (Slot n)) :
    ParticleMatch V (fineX u f) (slotX n u W) := by
  rw [x_particles]
  exact (ParticleMatch.eraseAt t a _).add (a.createAt _)

include t in
theorem match_Y (a : ParticleMatch V f W) (u : Test (Slot n)) :
    ParticleMatch V (fineY u f) (slotY n u W) := by
  rw [y_particles]
  exact (a.createAt _).add (ParticleMatch.eraseAt t a _)

include t in
theorem match_column (a : ParticleMatch V f W) (u : Test (Slot n)) :
    ParticleMatch V (fineColumn u f) (originalColumn n u W) :=
  (match_X t a u).add (match_Y t a (u ᵥ* charge))

def fineWord (B : Test (Slot n) → Module.End ℂ (State n)) (s : List (Test (Slot n))) :=
  (s.map B).prod

omit [NeZero n] in
theorem match_list {B : Test (Slot n) → Module.End ℂ (State n)} {D : Occupied.Column (Slot n)}
    (p : ∀ {f W}, ParticleMatch V f W → ∀ u, ParticleMatch V (B u f) (D u W))
    (s : List (Test (Slot n))) (a : ParticleMatch V f W) :
    ParticleMatch V (fineWord B s f) (actWord D s W) := by
  induction s with
  | nil => exact a
  | cons u s ih => exact p ih u

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.ParticleMatch.createAt
#print axioms XuGap.MagneticGrid.ParticleMatch.eraseAt
#print axioms XuGap.MagneticGrid.match_X
#print axioms XuGap.MagneticGrid.match_Y
#print axioms XuGap.MagneticGrid.match_column
#print axioms XuGap.MagneticGrid.match_list
