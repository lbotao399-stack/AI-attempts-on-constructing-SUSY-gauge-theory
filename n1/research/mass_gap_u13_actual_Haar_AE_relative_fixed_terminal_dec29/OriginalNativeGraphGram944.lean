import BandData

namespace XuGap.MagneticGrid
noncomputable section
open scoped InnerProductSpace BigOperators
open Finset Matrix
open Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
variable {n : ℕ} [NeZero n] {U : Config n} {B : ℝ}
set_option maxHeartbeats 1800000

omit [NeZero n] in
theorem originalGraphOnFieldsAdd944 (M N : Op n) (v : Fields n) :
    onFields (M+N) v=onFields M v+onFields N v:=by
  apply (flatten n).injective
  rw [map_add,flatten_onFields,flatten_onFields,flatten_onFields,add_mulVec]

theorem originalGraphReadGram944 (d : Band U B) (u v : Fields n)
    (hu : u ∈ occupied d.H) (hv : v ∈ occupied d.H) :
    ⟪onFields (d.H+d.C₀) u,onFields (d.H+d.C₀) v⟫_ℂ =
      ⟪u,v⟫_ℂ + ⟪onFields d.C₀ u,onFields d.C₀ v⟫_ℂ:=by
  have hu' : onFields d.H u=u:=by
    obtain ⟨x,rfl⟩:=hu
    rw [onFields_mul,d.hh]
  have hv' : onFields d.H v=v:=by
    obtain ⟨x,rfl⟩:=hv
    rw [onFields_mul,d.hh]
  have h1 : ⟪u,onFields d.C₀ v⟫_ℂ=0:=by
    rw [←hu',onFields_star,d.hH,onFields_mul,d.hc]
    simp [onFields]
  have h2 : ⟪onFields d.C₀ u,v⟫_ℂ=0:=inner_eq_zero_symm.mp (by
    rw [←hv',onFields_star,d.hH,onFields_mul,d.hc]
    simp [onFields])
  rw [originalGraphOnFieldsAdd944,originalGraphOnFieldsAdd944,hu',hv',
    inner_add_left,inner_add_right,inner_add_right,h1,h2,add_zero,zero_add]

theorem originalGraphReadNorm944 (d : Band U B) (u : Fields n)
    (hu : u ∈ occupied d.H) :
    ‖onFields (d.H+d.C₀) u‖^2 = ‖u‖^2+‖onFields d.C₀ u‖^2:=by
  have h:=originalGraphReadGram944 d u u hu hu
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

#print axioms originalGraphOnFieldsAdd944
#print axioms originalGraphReadGram944
#print axioms originalGraphReadNorm944
end
end XuGap.MagneticGrid
