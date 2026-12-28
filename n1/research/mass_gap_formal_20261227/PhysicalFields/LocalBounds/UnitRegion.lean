import LocalBounds.OrderedLocal

/-!
# Rescaling a strict spacelike margin

The pullback of an open set is used also for tests that vanish on
part of their closed support.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
variable {O V : Set Spacetime} {x y : Spacetime} {a : ℝ}

def Compose.unitRegion (r : ℝ) (O : Set Spacetime) : Set Spacetime :=
  (fun x : Spacetime => r⁻¹ • x) ⁻¹' O

theorem Compose.unit_open (r : ℝ) (ho : IsOpen O) : IsOpen (unitRegion r O) :=
  ho.preimage (continuous_const.smul continuous_id)

theorem Compose.unit_apart (hr : 0 < r) (sep : Apart O V) :
    Apart (unitRegion r O) (unitRegion r V) := by
  intro u hu v hv
  have h := sep (r⁻¹ • u) hu (r⁻¹ • v) hv
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr hr),map_smul,map_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le] at h
  exact lt_of_mul_lt_mul_left h (inv_pos.mpr hr).le

theorem Compose.unit_diamond (hr : 0 < r) (x : Spacetime) (a : ℝ) :
    unitRegion r (diamond x a) = diamond (r • x) (r*a) := by
  ext z
  change |(r⁻¹ • z) 0-x 0|+‖space (r⁻¹ • z)-space x‖ < a ↔
    |z 0-(r • x) 0|+‖space z-space (r • x)‖ < r*a
  have ar (b : ℝ) : r*|b| = |r*b| := by rw [abs_mul,abs_of_pos hr]
  have nr (w : Spatial) : r*‖w‖ = ‖r • w‖ := by rw [norm_smul,Real.norm_of_nonneg hr.le]
  conv_lhs => rw [← mul_lt_mul_left hr,mul_add,ar,nr]
  simp only [mul_sub,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hr.ne',map_smul,
    smul_sub,smul_inv_smul₀ hr.ne']

theorem Compose.unit_inside (hr : 0 < r) {f : TimeTest}
    (h : ∀ t, f t ≠ 0 → x + t • basis 0 ∈ O) :
    ∀ t, timeDilate f r⁻¹ t ≠ 0 → r • x + t • basis 0 ∈ unitRegion r O := by
  intro t ht
  rw [timeDilate_apply _ (inv_pos.mpr hr)] at ht
  change r⁻¹ • (r • x + t • basis 0) ∈ O
  rw [smul_add,inv_smul_smul₀ hr.ne',smul_smul]
  exact h _ (fun h0 => ht (by rw [h0,smul_zero]))

#print axioms XuGap.Compose.unit_open
#print axioms XuGap.Compose.unit_apart
#print axioms XuGap.Compose.unit_diamond
#print axioms XuGap.Compose.unit_inside
end XuGap
