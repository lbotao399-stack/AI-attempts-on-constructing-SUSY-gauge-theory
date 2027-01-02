import ActualPhysicalRowMatrixRegistration432
import Mathlib.Tactic

/-! Single concrete original first physical scalar input, not
independently chosen for each local owner. The original coupling
delay and analytic row envelopes are documented separately. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualFirstPhysicalTauJan02432 (y:ℝ):ℝ :=
  (Real.sqrt y)⁻¹ * Real.exp ((Real.log (Real.log y))^2)

def actualFirstPhysicalRowScaleChoice432 (h:ActualHardRowConstants)
    (s:ActualFirstSoftConstants)(x y rsel:ℝ):ActualPhysicalRowScalars where
  bf:=min (1/16) (h.cdfine/32)
  t:=actualFirstPhysicalTauJan02432 y
  bc:=s.cdout/16
  tc:=actualFirstPhysicalTauJan02432 x
  rsel:=rsel

theorem actualFirstPhysicalRowScalePositive432 (h:ActualHardRowConstants)
    (s:ActualFirstSoftConstants)(x y rsel:ℝ)(hc:0<h.cdfine)(hs:0<s.cdout)
    (hx:0<x)(hy:0<y)(hr:0<rsel):
    let v:=actualFirstPhysicalRowScaleChoice432 h s x y rsel
    0<v.bf ∧ v.bf<min (1/8) (h.cdfine/16) ∧ 0<v.bc ∧ v.bc<s.cdout/8 ∧
      0<v.t ∧ 0<v.tc ∧ 0<v.rsel:=by
  dsimp [actualFirstPhysicalRowScaleChoice432,actualFirstPhysicalTauJan02432]
  refine ⟨lt_min (by norm_num) (by positivity),lt_min ?_ ?_,by positivity,by linarith,
    mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hy)) (Real.exp_pos _),
    mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hx)) (Real.exp_pos _),hr⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · exact (min_le_right _ _).trans_lt (by linarith)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPhysicalRowScalePositive432
