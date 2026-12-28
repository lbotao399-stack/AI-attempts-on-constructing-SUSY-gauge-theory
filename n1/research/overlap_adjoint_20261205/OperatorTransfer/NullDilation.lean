import FrameMap

/-!
# Simultaneous low passes on three transfer widths

In the null frame divide the first, middle and last coordinates
by e t^5, e t^4 and t^4 respectively. Halving t acts on the
result by a fixed dilation independent of e.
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

def diagonal (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : Change where
  toFun k := coordinates.symm ![k 0/a,k 1/b,k 2/b,k 3/c]
  invFun k := coordinates.symm ![k 0*a,k 1*b,k 2*b,k 3*c]
  left_inv k := by
    ext i
    fin_cases i
    · exact div_mul_cancel₀ _ ha
    · exact div_mul_cancel₀ _ hb
    · exact div_mul_cancel₀ _ hb
    · exact div_mul_cancel₀ _ hc
  right_inv k := by
    ext i
    fin_cases i
    · exact mul_div_cancel_right₀ _ ha
    · exact mul_div_cancel_right₀ _ hb
    · exact mul_div_cancel_right₀ _ hb
    · exact mul_div_cancel_right₀ _ hc
  map_add' x y := by
    rw [← map_add]
    apply congrArg coordinates.symm
    funext i
    fin_cases i <;> simp [add_div]
  map_smul' r x := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg coordinates.symm
    funext i
    fin_cases i <;> simp [mul_div_assoc]
  continuous_toFun := by
    apply coordinates.symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    apply coordinates.symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

def zoom (hd : det z (perp z) = 1) (he : 0 < e) (ht : 0 < t) : Change :=
  (frameChange hd).trans (diagonal (e*t^5) (e*t^4) (t^4)
    (by positivity) (by positivity) (by positivity))

def doubling : Change :=
  diagonal (1/32) (1/16) (1/16) (by norm_num) (by norm_num) (by norm_num)

theorem zoom_half (hd : det z (perp z) = 1) (he : 0 < e) (ht : 0 < t)
    (k : Momentum) :
    zoom hd he (half_pos ht) k = doubling (zoom hd he ht k) := by
  ext i
  fin_cases i
  · change (frameMap z k) 0 / (e*(t/2)^5) = (frameMap z k) 0 / (e*t^5) / (1/32)
    field_simp
    norm_num
  · change (frameMap z k) 1 / (e*(t/2)^4) = (frameMap z k) 1 / (e*t^4) / (1/16)
    field_simp
    norm_num
  · change (frameMap z k) 2 / (e*(t/2)^4) = (frameMap z k) 2 / (e*t^4) / (1/16)
    field_simp
    norm_num
  · change (frameMap z k) 3 / ((t/2)^4) = (frameMap z k) 3 / t^4 / (1/16)
    field_simp
    norm_num

theorem zoom_slots (hd : det z (perp z) = 1) (he : 0 < e) (ht : 0 < t)
    (k : Momentum) :
    let u := zoom hd he ht k
    rayCoordinate z k = e*t^5*u 0 ∧ (transverse z k).re = e*t^4*u 1 ∧
    (transverse z k).im = e*t^4*u 2 ∧ rayCoordinate (perp z) k = t^4*u 3 := by
  exact ⟨(mul_div_cancel₀ _ (by positivity : e*t^5 ≠ 0)).symm,
    (mul_div_cancel₀ _ (by positivity : e*t^4 ≠ 0)).symm,
    (mul_div_cancel₀ _ (by positivity : e*t^4 ≠ 0)).symm,
    (mul_div_cancel₀ _ (by positivity : t^4 ≠ 0)).symm⟩


theorem zoom_norm (hd : det z (perp z) = 1) (he : 0 < e) (ht : 0 < t)
    (k : Momentum) :
    let u := zoom hd he ht k
    ‖frameMap z k‖^2 =
      (e*t^5)^2*(u 0)^2 + (e*t^4)^2*(u 1)^2 + (e*t^4)^2*(u 2)^2 + (t^4)^2*(u 3)^2 := by
  intro u
  obtain ⟨a,b,c,d⟩ := zoom_slots hd he ht k
  rw [four_sq]
  change (rayCoordinate z k)^2 + (transverse z k).re^2 +
    (transverse z k).im^2 + (rayCoordinate (perp z) k)^2 = _
  simp only [a,b,c,d,mul_pow,u]

theorem zoom_shrinks (hd : det z (perp z) = 1) (he : e ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (k : Momentum) :
    ‖k‖ ≤ t^4 * ‖zoom hd he.1 ht.1 k‖ := by
  refine (frame_bounds hd k).1.trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  have a : e*t^4 ≤ t^4 := mul_le_of_le_one_left (by positivity) he.2
  have b : e*t^5 ≤ t^4 := by
    rw [pow_succ,← mul_assoc]
    exact (mul_le_of_le_one_right (by have := he.1; positivity) ht.2).trans a
  have h := he.1
  have h' := ht.1
  rw [mul_pow,zoom_norm hd h h',four_sq,mul_add,mul_add,mul_add]
  gcongr

theorem zoom_first (hd : det z (perp z) = 1) (he : e ∈ Ioc (0:ℝ) 1) (k : Momentum) :
    e * ‖zoom hd he.1 zero_lt_one k‖ ≤ 2 * ‖k‖ := by
  refine le_trans ?_ (frame_bounds hd k).2
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [zoom_norm hd he.1 zero_lt_one,mul_pow,four_sq,mul_add,mul_add,mul_add]
  simp only [one_pow,mul_one]
  have h := he.1
  have h' := he.2
  gcongr
  exact pow_le_one₀ h.le h'

#print axioms XuGap.EnergyUnits.zoom_half
#print axioms XuGap.EnergyUnits.zoom_slots
#print axioms XuGap.EnergyUnits.zoom_norm
#print axioms XuGap.EnergyUnits.zoom_shrinks
#print axioms XuGap.EnergyUnits.zoom_first
end EnergyUnits
end XuGap
