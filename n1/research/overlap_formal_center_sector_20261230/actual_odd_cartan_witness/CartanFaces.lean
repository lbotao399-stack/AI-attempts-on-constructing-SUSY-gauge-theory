import CartanPhase
import ZRot

/-! An actual periodic SU(2) background and its exact corrected faces. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def magnetic (N : Side) (l : Label) (α : Axis → ℝ) : Bkg N := fun e => zrot (angle l α e)

theorem zrot_sub (s t : ℝ) : zrot (s-t) = zrot s * (zrot t)⁻¹ := by
  rw [sub_eq_add_neg,zrot_add,zrot_neg]

theorem magnetic_square (l : Label) (α : Axis → ℝ) (x : Site N) (i j : Axis) :
    travel (magnetic N l α) x (square i j) = zrot (curl (angle l α) x i j) := by
  rw [square_product,curl,zrot_sub,zrot_add,zrot_add]
  rfl

theorem central_shift (s : ℝ) (m : ℤ) (h : m = 1 ∨ m = -1) :
    central * zrot ((s-Real.pi)*(m:ℝ)) = zrot (s*(m:ℝ)) := by
  rcases h with rfl|rfl
  · rw [← zrot_pi,← zrot_add]
    congr 1
    push_cast
    ring
  have inv : central⁻¹ = central := by
    apply group.mat_injective
    change fund central⁻¹ = fund central
    rw [fund_inv,fund_central,star_neg,star_one]
  rw [← inv,← zrot_pi,← zrot_neg,← zrot_add]
  congr 1
  push_cast
  ring

theorem magnetic_corrected (l : Label) (α : Axis → ℝ) (x : Site N) (i j : Axis) :
    corrected (sheets (form l)) (magnetic N l α) x i j =
      zrot (strength N * (fluxM l i j : ℝ)) := by
  rw [corrected,magnetic_square]
  by_cases eq : i = j
  · subst j
    simp [sheets,form_diag,fluxM,curl]
  rw [angle_curl _ _ _ _ _ eq]
  by_cases xi : x i = -1
  · by_cases xj : x j = -1
    · simp only [sheets,xi,xj,and_self,if_true,wrapX,mul_one]
      have s := flux_sign l i j
      split at s
      · rename_i hs
        rw [if_pos hs]
        exact central_shift _ _ s
      rename_i hs
      simp [hs,s]
    simp [sheets,wrapX,xj]
  simp [sheets,wrapX,xi]

theorem magnetic_chord (l : Label) (α : Axis → ℝ) (x : Site N) (i j : Axis) :
    ‖1 - fund (corrected (sheets (form l)) (magnetic N l α) x i j)‖ ≤ strength N := by
  rw [magnetic_corrected]
  exact (zrot_chord _).trans (face_angle_le _ _ _ _)

theorem magnetic_witness (N : Side) (l : Label) (α : Axis → ℝ)
    (h : strength N < 1/120) : magnetic N l α ∈ WitnessDomain (sheets (form l)) := by
  intro x i j _
  rw [magnetic_corrected]
  exact zrot_witness _ ((face_angle_le _ _ _ _).trans_lt h)

#print axioms zrot_sub
#print axioms magnetic_square
#print axioms central_shift
#print axioms magnetic_corrected
#print axioms magnetic_chord
#print axioms magnetic_witness
end Actual1655.EvenFlux
