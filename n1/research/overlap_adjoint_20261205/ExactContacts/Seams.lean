import CoverSeam
import LatticeDag.PeriodicAlgebra

/-!
# Identifying the two definitions of the one-flux plaquette

The equality is in the fundamental representation, so it retains
the central sign at a simultaneous crossing.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.MagneticGrid
open XuGap.NativePTransitions947 XuGap.NativePSU2947
namespace ExactContacts.Marked
variable {n : ℕ}

theorem one_winding (i : Fin 4) :
    gamma (Pi.single i 1) = unitaryLink (Magnetic.omega i) := by
  fin_cases i <;> simp [gamma,Pi.single_apply] <;> apply Units.ext <;> rfl

theorem wound (x : Site n) (i : Fin 4) :
    gamma (wind x i) = unitaryLink (LatticeDag.Periodic.step x i) := by
  rw [wind,LatticeDag.Periodic.step]
  split
  · apply one_winding
  simp only [gamma,Pi.zero_apply,zpow_zero,one_mul]
  apply Units.ext
  rfl

theorem seam_eq (U : Config n) (x : Site n) (i : Fin 4) :
    seam U (x,i) = Magnetic.seamLink U x i := by
  rw [LatticeDag.Periodic.seamLink_eq]
  have h := seam_matrix U x i
  rw [wound,← unitary_product] at h
  exact Subtype.ext (Subtype.ext (congrArg Units.val h))

variable [NeZero n]

theorem boundary_link (U : Config n) (x : Site n) (i j : Fin 4) :
    unitaryLink (Magnetic.lift U (advance (Magnetic.embed x) i,j)) =
      gamma (wind x i) * unitaryLink (U (advance x i,j)) * (gamma (wind x i))⁻¹ := by
  simp only [Magnetic.lift,LatticeDag.Periodic.twist_step,LatticeDag.Periodic.fold_step,
    wound,unitary_product]
  apply Units.ext
  rfl

theorem inside_link (U : Config n) (x : Site n) (i : Fin 4) :
    unitaryLink (Magnetic.lift U (Magnetic.embed x,i)) = unitaryLink (U (x,i)) := by
  simp [Magnetic.lift,LatticeDag.Periodic.twist_embed,LatticeDag.Periodic.fold_embed]

theorem square_eq (U : Config n) (x : Site n) (i j : Fin 4) :
    plaquette (Magnetic.lift U) (Magnetic.embed x) i j = (coverSquare U x i j : Mat) := by
  let V := Magnetic.lift U
  let a := Magnetic.embed x
  change ((unitaryLink (V (a,i)) * unitaryLink (V (advance a i,j)) *
    (unitaryLink (V (advance a j,i)))⁻¹ * (unitaryLink (V (a,j)))⁻¹ : XuGap.NativePTransitions947.U)
    : Mat) = _
  unfold V a
  rw [inside_link,inside_link,boundary_link,boundary_link]
  rfl

end ExactContacts.Marked
