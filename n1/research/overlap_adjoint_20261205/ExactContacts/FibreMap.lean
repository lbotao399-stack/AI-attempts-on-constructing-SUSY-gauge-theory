import ExactContacts.ColourDomain
import XuGap.ActualU1WilsonFrameU01

/-!
# The diagonal colour rotation as a continuous linear map
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}

def fibres (A : Site n → Mat3) : Op n :=
  blockShift (Equiv.refl _) (fun x => fiberColor (A x))

def assemble (n : ℕ) : (Site n → Mat3) →L[ℂ] Op n :=
  LinearMap.toContinuousLinearMap {
    toFun := fibres
    map_add' := by
      intro A B
      ext i j
      simp only [fibres,blockShift,Pi.add_apply,fiberColor,Matrix.kronecker_add,Matrix.add_apply]
      split <;> simp
    map_smul' := by
      intro c A
      ext i j
      simp only [fibres,blockShift,Pi.smul_apply,fiberColor,Matrix.kronecker_smul,
        Matrix.smul_apply,RingHom.id_apply]
      split <;> simp }

theorem assemble_apply (A : Site n → Mat3) : assemble n A = fibres A := rfl

theorem assemble_one : assemble n (fun _ => 1) = 1 := by
  rw [assemble_apply]
  simp only [fibres,fiberColor_one,blockShift_one]

theorem assemble_star (A : Site n → Mat3) :
    star (assemble n A) = assemble n (fun x => star (A x)) := by
  rw [assemble_apply,assemble_apply]
  simp only [fibres,blockShift_star,fiberColor_star]
  rfl

theorem assemble_bound (p : 0 ≤ δ) (A : Site n → Mat3) (h : ∀ x, ‖A x - 1‖ ≤ δ) :
    ‖assemble n A - 1‖ ≤ δ := by
  rw [←assemble_one,←map_sub]
  apply blockShift_norm_le _ _ _ p
  exact fun x => (fiberColor_norm_le _).trans (h x)

theorem colour_diff (h : denom u z ≠ 0) : DifferentiableAt ℂ (colour u) z := by
  have i : DifferentiableAt ℂ (denom u) z := by unfold denom; fun_prop
  apply (i.inv h).smul
  unfold numerator
  fun_prop

end ExactContacts.Radial
