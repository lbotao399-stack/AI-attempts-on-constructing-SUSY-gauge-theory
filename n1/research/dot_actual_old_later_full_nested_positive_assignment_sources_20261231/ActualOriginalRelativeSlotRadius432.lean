import Mathlib.Tactic

/-! Original Regions (2) physical vs relative slot radii.
b_L is increased to ≥1, so the absolute physical h r_L
is never ≤1. Choosing h after L makes RELATIVE r_L small
and h r_L≤h, not h r_L≤1. -/
namespace Step17Source.Occupied.Marked
noncomputable section

theorem actualOriginalRelativeSlotRadius432
    (h s b σ:ℝ)(hh:0<h)(hb:0≤b)(hs:0≤s)(hσ:0<σ)
    (hOpen:s≤σ)(hPair:2*Real.sqrt b≤h*σ):
    s+2*(Real.sqrt b/h)≤2*σ ∧
      h*s+2*Real.sqrt b≤h*(2*σ):=by
  have hp:2*(Real.sqrt b/h)≤σ:=by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hh).mpr (by simpa [mul_comm] using hPair)
  refine ⟨by linarith,?_⟩
  have he:h*(s+2*(Real.sqrt b/h))=h*s+2*Real.sqrt b:=by
    field_simp [hh.ne'];ring
  rw [←he]
  exact mul_le_mul_of_nonneg_left (by linarith) hh.le

theorem actualOriginalAbsoluteSlotRadius_le_h432
    (h s b:ℝ)(hh:0<h)(hb:1≤b)(hs:0≤s)(hs1:s≤1/2)
    (hPair:4*Real.sqrt b≤h):
    2≤h*s+2*Real.sqrt b ∧ h*s+2*Real.sqrt b≤h:=by
  have hb0:0≤b:=by linarith
  have hroot:1≤Real.sqrt b:=by
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb
  constructor
  · nlinarith [mul_nonneg hh.le hs]
  · have hmul:=mul_le_mul_of_nonneg_left hs1 hh.le
    linarith

end
end Step17Source.Occupied.Marked
