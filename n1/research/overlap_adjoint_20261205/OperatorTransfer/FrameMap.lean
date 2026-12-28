import NullFrame

/-!
# The nonsingular Pauli coordinate map

Use the ray, both real coordinates of the mixed entry and the
opposite ray, in this order. The same map pairs a perpendicular
spatial displacement with the two middle coordinates.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

local notation "LinearChange" => Momentum →ₗ[ℝ] Momentum
local notation "Change" => Momentum ≃L[ℝ] Momentum

open SpatialInsertion
variable {I : Finset UniformGradient.Chart} {z : Z} {e t : ℝ}

theorem four_sq (k : Momentum) : ‖k‖^2 = k 0^2 + k 1^2 + k 2^2 + k 3^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_two]
  change k 0*k 0 + (k 1*k 1 + (k 2*k 2 + k 3*k 3)) = _
  ring

def frameMap (z : Z) : LinearChange where
  toFun k := coordinates.symm ![rayCoordinate z k,(transverse z k).re,
    (transverse z k).im,rayCoordinate (perp z) k]
  map_add' x y := by
    have h : transverse z (x+y) = transverse z x + transverse z y := by
      simp [transverse,symbol]; ring
    rw [h,← map_add]
    apply congrArg coordinates.symm
    funext i
    fin_cases i <;> simp
  map_smul' r x := by
    have h : transverse z (r • x) = (r:ℂ) * transverse z x := UniformGradient.symbol_scale _ _ _ _
    simp only [RingHom.id_apply,h,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
      ← map_smul]
    apply congrArg coordinates.symm
    funext i
    fin_cases i <;> simp [map_smul]

theorem frame_norm (hd : det z (perp z) = 1) (k : Momentum) :
    2*‖frameMap z k‖^2 = 2*‖k‖^2 + (rayCoordinate z k)^2 + (rayCoordinate (perp z) k)^2 := by
  have h := null_det hd k
  rw [Complex.normSq_apply] at h
  have u := null_trace hd k
  rw [four_sq,four_sq]
  change 2*((rayCoordinate z k)^2 + (transverse z k).re^2 +
    (transverse z k).im^2 + (rayCoordinate (perp z) k)^2) = _
  linear_combination -2*h + (rayCoordinate z k + rayCoordinate (perp z) k + 2*k 0)*u

theorem frame_bounds (hd : det z (perp z) = 1) (k : Momentum) :
    ‖k‖ ≤ ‖frameMap z k‖ ∧ ‖frameMap z k‖ ≤ 2 * ‖k‖ := by
  have a : (rayCoordinate z k)^2 + (rayCoordinate (perp z) k)^2 ≤ ‖frameMap z k‖^2 := by
    rw [four_sq]
    change _ ≤ (rayCoordinate z k)^2 + (transverse z k).re^2 +
      (transverse z k).im^2 + (rayCoordinate (perp z) k)^2
    nlinarith [sq_nonneg (transverse z k).re,sq_nonneg (transverse z k).im]
  have b := frame_norm hd k
  constructor <;> nlinarith [norm_nonneg k,norm_nonneg (frameMap z k),
    sq_nonneg (rayCoordinate z k),sq_nonneg (rayCoordinate (perp z) k)]

def frameChange (hd : det z (perp z) = 1) : Change :=
  let A := frameMap z
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro k h
    have hh := (frame_bounds hd k).1
    rw [show frameMap z k = 0 from h,norm_zero] at hh
    exact norm_le_zero_iff.mp hh
  (LinearEquiv.ofBijective A ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv


theorem frame_pair (hd : det z (perp z) = 1) (w : Momentum) (hw : w 0 = 0)
    (hp : ray z w = 0) (k : Momentum) :
    ⟪w,k⟫_ℝ = (frameMap z w) 1 * (frameMap z k) 1 + (frameMap z w) 2 * (frameMap z k) 2 := by
  have h₀ : rayCoordinate z w = 0 :=
    Complex.ofReal_eq_zero.mp ((ray_coordinate z w).trans hp)
  have h₃ : rayCoordinate (perp z) w = 0 := by linarith [null_trace hd w]
  have he : ⟪w,k⟫_ℝ = ⟪frameMap z w,frameMap z k⟫_ℝ := by
    have h := frame_norm hd (w+k)
    rw [map_add,map_add,map_add,h₀,h₃,zero_add,zero_add,norm_add_sq_real,norm_add_sq_real] at h
    have a := frame_norm hd w
    rw [h₀,h₃] at a
    linarith [frame_norm hd k]
  rw [he,PiLp.inner_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_two]
  change (frameMap z k) 0 * rayCoordinate z w +
    ((frameMap z k) 1 * (frameMap z w) 1 +
      ((frameMap z k) 2 * (frameMap z w) 2 + (frameMap z k) 3 * rayCoordinate (perp z) w)) = _
  rw [h₀,h₃]
  ring

#print axioms XuGap.EnergyUnits.four_sq
#print axioms XuGap.EnergyUnits.frame_norm
#print axioms XuGap.EnergyUnits.frame_bounds
#print axioms XuGap.EnergyUnits.frame_pair
end EnergyUnits
end XuGap
