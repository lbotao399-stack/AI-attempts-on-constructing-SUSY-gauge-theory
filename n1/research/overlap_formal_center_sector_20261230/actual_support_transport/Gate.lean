import FieldBasis
import Pauli
import FockTransport
import TensorBound

/-! The actual Pauli frame, charge orientation and ordered coefficient client. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Fock YM.CF.SU YM.CF.SU.Pair YM.CF.Lat
open Actual1655.Physical Majorana1655
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.Transport
variable {N : Side} {v : ℕ}

def axes : UNI Slot :=
  ⟨(1 : Op (Fin 1)) ⊗ₖ B, Matrix.kronecker_mem_unitary (unitary _).one_mem B_unitary⟩

theorem axes_det : axes.val.det = -1 := by
  simp [axes,Matrix.det_kronecker,B_det]

theorem axes_pair : axes.valᵀ * portMetric * axes.val = 1 := by
  simp only [axes,portMetric,transpose_kron,Matrix.transpose_one,op_kron_mul,
    one_mul,B_pair,Matrix.one_kronecker_one]

theorem axes_matter (g : E) :
    (rotateMatter axes g).val = (1 : Op (Fin 1)) ⊗ₖ ad g := by
  rw [rotate_entry,ad_eq,matter_matrix]
  simp only [axes,triple,op_star_kron,star_one,op_kron_mul,one_mul]

theorem axes_charge (U : Bkg N) :
    (fieldU N axes).valᵀ * actualCharge U * (fieldU N axes).val = realCharge N :=
  charge_congr axes axes_pair U

theorem axes_volume (e : Site N ≃ Fin v) :
    (fieldU N axes).val.det = 1 ∧ (rowMap e axes).det = 1 :=
  ⟨field_det N axes axes_det, row_det e axes axes_det⟩

def realStart (e : Site N ≃ Fin v) (U : Bkg N) :=
  pull e (realCharge N * (rotated axes U).overlap)

theorem axes_start (e : Site N ≃ Fin v) (U : Bkg N) (cap : PlaqBound matter U (1/60)) :
    rowMap e axes * startMatrix e U * (rowMap e axes)ᵀ = realStart e U := by
  simpa [massMatrix,realMass,startMatrix,realStart] using row_mass e axes axes_pair U cap 0

theorem axes_end (e : Site N ≃ Fin v) (U : Bkg N) :
    rowMap e axes * endMatrix e U * (rowMap e axes)ᵀ = blockCharge false v := by
  rw [endMatrix,pull_charge,row_charge e axes axes_pair U]

theorem axes_pencil (e : Site N ≃ Fin v) (U : Bkg N) (cap : PlaqBound matter U (1/60))
    (m : ℂ) : realMass e axes U m = affine (realStart e U) (blockCharge false v) m := by
  rw [← row_mass e axes axes_pair U cap,← axes_end e U,← axes_start e U cap,
    pencil,affine_map]

theorem axes_input (e : Site N ≃ Fin v) (U : Bkg N) (cap : PlaqBound matter U (1/60))
    (m : ℂ) : LaplaceInput (realStart e U) (blockCharge false v) m increasing
      (onWave (pf (realMass e axes U m))) := by
  rw [axes_pencil e U cap,← axes_end e U,← axes_start e U cap]
  exact original_input _ _ (congruence_skew _ _ (pull_skew e (actual_skew U cap)))
    (congruence_skew _ _ (end_skew e U)) m

theorem axes_orientation (e : Site N ≃ Fin v) (U : Bkg N) (n : ℕ)
    (size : v = (2*n)^4) : pf (realMass e axes U 1) Finset.univ = 1 := by
  subst v
  simpa [realMass,charge_flat] using original_block false n

theorem axes_top (e : Site N ≃ Fin v) (U : Bkg N) (cap : PlaqBound matter U (1/60))
    (m : ℂ) (left : Bool) (rows : List (Model N → ℂ)) :
    (inserted left (realMass e axes U m) (pullRows e rows)).ofLp Finset.univ =
    (inserted left (massMatrix e U m) (pullRows e (rows.map (portRow axes)))).ofLp
      Finset.univ := by
  have eq := top_one left (rowMap e axes) (axes_volume e).2 (massMatrix e U m)
    (pullRows e (rows.map (portRow axes)))
  rw [row_mass e axes axes_pair U cap,transport_rows] at eq
  exact eq

theorem axes_tests (U : Bkg N) (cap : PlaqBound matter U (1/60)) (n : ℕ)
    (even : N.val = 2*n) (e : Site N ≃ Fin (N.val^4)) (rows : List (Model N → ℂ))
    (left : Bool) (d : ℕ) (size : 12*N.val^4 = 2*d + rows.length) (g : ℕ → ℂ) :
    let p := numerator left (realStart e U) (blockCharge false (N.val^4))
      d (pullRows e rows) (ascending (N.val^4))
    let q := numerator left (startMatrix e U) (endMatrix e U) d
      (pullRows e (rows.map (portRow axes))) (ascending (N.val^4))
    saturation p g = saturation q g ∧ mass p g = mass q g := by
  have h := lattice_tests U cap n even e (rowMap e axes) (row_charge e axes axes_pair U)
    (rows.map (portRow axes)) left d (by rw [List.length_map,size]) g
  dsimp only at h
  rw [transport_rows] at h
  have eq := congrArg (fun A : Op (Slots (N.val^4)) => numerator left A
    (blockCharge false (N.val^4)) d (pullRows e rows) (ascending (N.val^4))) (axes_start e U cap)
  dsimp only at eq ⊢
  rw [← eq]
  exact h

#print axioms axes_det
#print axioms axes_pair
#print axioms axes_matter
#print axioms axes_charge
#print axioms axes_volume
#print axioms axes_start
#print axioms axes_end
#print axioms axes_pencil
#print axioms axes_input
#print axioms axes_orientation
#print axioms axes_top
#print axioms axes_tests
end Actual1655.Transport
