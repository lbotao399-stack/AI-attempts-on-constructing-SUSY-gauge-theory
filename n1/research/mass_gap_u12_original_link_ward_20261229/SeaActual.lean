import XuGap.SeaGrid
import XuGap.SeaPlane
import XuGap.AxialSymmetry

/-!
# The actual admitted squared singular-value decomposition

At a repeated level one gets the complete orthogonal projector. Charge
symmetry and compatibility with both overlap operators are consequences
of the regulator, independent of the eigenvectors in the construction.
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β : ℝ} (ha : gaugeDensity β U ≠ 0)

include ha

theorem square_positive : (square U).PosSemidef := by
  rw [← square_actual U ha]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem budget_positive : (1-square U).PosSemidef := by
  rw [← square_complement U ha]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def seaHeights : Heights (square U) :=
  heightsOf (square U) (square_positive U ha) (budget_positive U ha)

theorem square_charge : (square U)ᵀ * charge = charge * square U := by
  have hf := fixed_mass β U masslessTuning ha
  rw [massive_zero,← hermD] at hf
  have ht := transpose_J _ (actual_axial U β ha).herm hf
  have hq : (square U)ᵀ * (-liftSpin spinJ) = -liftSpin spinJ * square U := by
    rw [square,Matrix.transpose_mul,mul_assoc,ht,← mul_assoc,ht,mul_assoc]
  rw [charge_factor,← mul_assoc,hq,mul_assoc,square_chir U ha,← mul_assoc]

variable (H : Heights (square U)) (x : ℝ)

theorem fibre_charge : (H.P x)ᵀ * charge = charge * H.P x :=
  level_transpose (H.fibre x) charge (square_charge U ha)

theorem fibre_chir : H.P x * chir = chir * H.P x :=
  transfer (H.fibre x) (H.fibre x) chir (level_move _ (square_chir U ha))

theorem fibre_q : H.P x * axialQ U = axialQ U * H.P x :=
  transfer (H.fibre x) (H.fibre x) (axialQ U) (level_move _ (square_q U ha))

theorem fibre_d : H.P x * overlap U = overlap U * H.P x :=
  transfer (H.fibre x) (H.fibre x) (overlap U) (level_move _ (square_d U ha))

theorem fibre_m (m : ℝ) : H.P x * massive U m = massive U m * H.P x := by
  simp only [massive,mul_add,add_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    one_mul,mul_one,fibre_d U ha H x]

#print axioms XuGap.Measured.Sea.square_positive
#print axioms XuGap.Measured.Sea.budget_positive
#print axioms XuGap.Measured.Sea.seaHeights
#print axioms XuGap.Measured.Sea.square_charge
#print axioms XuGap.Measured.Sea.fibre_charge
#print axioms XuGap.Measured.Sea.fibre_chir
#print axioms XuGap.Measured.Sea.fibre_q
#print axioms XuGap.Measured.Sea.fibre_d
#print axioms XuGap.Measured.Sea.fibre_m

end XuGap.Measured.Sea
