import SorClaim
import PmvSwap

/-!
# Dilation and translation on compactly supported test functions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {r d : ℝ} {w : Window} {m : ℕ}

theorem move_apply (hr : 0 < r) (d : ℝ) (h : Test) (x : E4) :
    move r d h x = h (r⁻¹ • x - d • e0) := by
  rw [move,Charges.dilate_apply hr.ne',shift_apply]

theorem move_eval (hr : 0 < r) (d : ℝ) (h : Test) (x : E4) :
    move r d h (r • (x + d • e0)) = h x := by
  rw [move_apply hr,inv_smul_smul₀ hr.ne',add_sub_cancel_right]

theorem move_reflect (hr : 0 < r) (d : ℝ) (h : Test) (x : E4) :
    move r d (FieldNodes.theta h) (r • (FieldNodes.flip x + d • e0)) = conj (h x) := by
  rw [move_eval hr,theta_apply,flip_flip]

theorem move_compact (hr : 0 < r) (d : ℝ) {h : Test} (hh : HasCompactSupport h) :
    HasCompactSupport (move r d h) := by
  have c : HasCompactSupport (PointProfiles.shift (d • e0) h) :=
    hh.comp_homeomorph (Homeomorph.subRight (d • e0))
  rw [move,Charges.dilate,dif_neg hr.ne']
  exact c.comp_homeomorph (ContinuousLinearEquiv.smulLeft
    (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')) : E4 ≃L[ℝ] E4).toHomeomorph

theorem move_support (hr : 0 < r) (d : ℝ) (h : Test) {x : E4}
    (hx : x ∈ tsupport (move r d h)) : r⁻¹ • x - d • e0 ∈ tsupport h := by
  have e : ⇑(move r d h) = h ∘ fun z : E4 => r⁻¹ • z - d • e0 := funext (move_apply hr d h)
  rw [e] at hx
  exact FieldNodes.tsupport_preimage h (u := fun z : E4 => r⁻¹ • z - d • e0) (by fun_prop) hx

theorem moves_in (hr : 0 < r) (d : ℝ) (f : Probe w) {x : E4}
    (hx : x ∈ tsupport (move r d f.f)) :
    w.lo ≤ r⁻¹ * x 0 - d ∧ r⁻¹ * x 0 - d ≤ w.hi := by
  simpa [e0] using f.times _ (move_support hr d _ hx)

theorem reflects_in (hr : 0 < r) (d : ℝ) (f : Probe w) {x : E4}
    (hx : x ∈ tsupport (move r d (FieldNodes.theta f.f))) :
    w.lo ≤ -(r⁻¹ * x 0 - d) ∧ -(r⁻¹ * x 0 - d) ≤ w.hi := by
  have e := f.times _ (theta_supp (move_support hr d _ hx))
  rw [flip_zero] at e
  simpa [e0] using e

#print axioms SmoothProfiles.move_apply
#print axioms SmoothProfiles.move_eval
#print axioms SmoothProfiles.move_reflect
#print axioms SmoothProfiles.move_compact
#print axioms SmoothProfiles.move_support
#print axioms SmoothProfiles.moves_in
#print axioms SmoothProfiles.reflects_in
end SmoothProfiles
