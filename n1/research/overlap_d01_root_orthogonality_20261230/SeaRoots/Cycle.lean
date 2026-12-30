import SeaRoots.Rotor
import SeaRoots.Scaling

/-! The simultaneous color rotation commutes through a whole path sum, with arbitrary complex amplitudes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem rotor_entry (a b : Fin 3) :
    adMatrix rotor a b = (1 : Mat3) (a+1) b := by
  obtain ⟨c,rfl⟩ : ∃ c : Fin 3, b = c + 1 := ⟨b-1,(sub_add_cancel b 1).symm⟩
  unfold adMatrix
  rw [adjColor_eq_colorCoeff,cycle_color,colorCoeff_basis,Matrix.one_apply]
  simp [apply_ite]

omit [NeZero n] in
theorem cycle_slot (y : Site n) (i : Fin 4) (a : Fin 3) (A : Mat3) :
    slotRow y i a (adMatrix rotor * A) = slotRow y i (a+1) A := by
  ext j
  simp only [slotRow,Matrix.mul_apply,rotor_entry]
  rw [← Matrix.mul_apply,one_mul]

def cycleSites (n : ℕ) : Frames n := fun _ => rotor

variable {x y : Site n}

theorem cycle_row (p : Walk x y) (i : Fin 4) (a : Fin 3) (U : Config n) :
    segment p i a (gauge (cycleSites n) U) =
      pull (cycleSites n) (segment p i (a+1) U) := by
  apply pull_by
  rw [segment,row_action,endpoints,adjoint_mul,adjoint_inverse,adjoint_mul,smul_mul_assoc,
    mul_assoc _ (star _),adjoint_unitaryL,mul_one,← mul_smul_comm]
  exact cycle_slot y i a _

theorem cycle_packet {ι : Type*} (x : Site n) (a : Fin 3)
    (I : Finset ι) (z : ι → ℂ) (p : ι → Route x) (U : Config n) :
    packet (x,a) I z p (gauge (cycleSites n) U) =
      pull (cycleSites n) (packet (x,a+1) I z p U) := by
  induction I using Finset.induction_on with
  | empty => simp [packet,pull]
  | @insert j K hj ih =>
    unfold packet at *
    rw [Finset.sum_insert hj,Finset.sum_insert hj,Pi.add_apply,Pi.add_apply,
      Pi.smul_apply,Pi.smul_apply,pull_add,pull_scale,ih]
    rw [ray,cycle_row]
    rfl

#print axioms XuGap.SeaRoots.rotor_entry
#print axioms XuGap.SeaRoots.cycle_slot
#print axioms XuGap.SeaRoots.cycleSites
#print axioms XuGap.SeaRoots.cycle_row
#print axioms XuGap.SeaRoots.cycle_packet

end XuGap.SeaRoots
