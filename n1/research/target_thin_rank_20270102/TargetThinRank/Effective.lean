import TargetThinRank.Extract
import TargetThinRank.Plane

/-! The error is per column. Both flags and transports may move with the cutoff. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {Ω : Type} {l : Filter Ω} {A : Ω → I → E →L[ℂ] ℂ}
variable {ν : ℕ} {U C : Ω → Fin ν → E} {P : Ω → Fin ν → E →L[ℂ] ℂ}
    {L : Ω → E ≃L[ℂ] E} {B : ℝ}

theorem eventual_lower (pos : 0 ≤ B)
    (tri : ∀ᶠ k in l, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) l (𝓝 0)) :
    ∀ᶠ k in l, lower (U k) (((1+B)^ν)⁻¹/2) := by
  have h : Tendsto (fun k => ∑ i, ‖C k i - U k i‖) l (𝓝 0) := by
    simpa only [norm_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => (err i).norm)
  have q : 0 < ((1+B)^ν)⁻¹/2 := by positivity
  filter_upwards [tri,h.eventually (gt_mem_nhds q)] with k ht he
  exact retain (triangular_lower ht pos) he.le

theorem effective (L : Ω → E ≃L[ℂ] E) (pos : 0 ≤ B)
    (tri : ∀ᶠ k in l, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) l (𝓝 0)) :
    ∀ᶠ k in l, Module.finrank ℂ (plane (L k) (U k)) = ν ∧
      ∀ x ∈ plane (L k) (U k), ∃ a, synthesis (U k) a = L k x ∧
        ‖a‖ ≤ 2 * (1+B)^ν * ‖(L k).toContinuousLinearMap‖ * ‖x‖ := by
  have q : 0 < ((1+B)^ν)⁻¹/2 := by positivity
  filter_upwards [eventual_lower pos tri err] with k h
  refine ⟨plane_rank _ h q,fun x hx => ?_⟩
  obtain ⟨a,e,r⟩ := expansion h q hx
  refine ⟨a,e,r.trans_eq ?_⟩
  simp only [div_div_eq_mul_div, div_inv_eq_mul]
  ring

end
end TargetThinRank

#print axioms TargetThinRank.eventual_lower
#print axioms TargetThinRank.effective
