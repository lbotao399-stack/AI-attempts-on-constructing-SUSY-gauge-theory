import ChargeLimit.TailDual

/-! A positive lower bound on the unit cross-section of the cone.
No nontriviality assumption on that cross-section is needed. -/
noncomputable section
open Paper Filter Set Metric
open scoped InnerProductSpace Topology
namespace ChargeLimit.Tubes
open Ordered
variable {k : ℕ}

lemma cone_smul {ξ : Bundle k} (h : ξ ∈ jointCone k) {t : ℝ} (ht : 0 ≤ t) :
    t • ξ ∈ jointCone k := by
  intro n
  rw [map_smul]
  exact ⟨fun e => by rw [(h n).1 e,smul_zero], weak_closed_smul (h n).2 ht⟩

def Margin (y : Bundle k) (δ : ℝ) : Prop :=
  ∀ ξ ∈ jointCone k, δ * ‖ξ‖ ≤ ⟪y,ξ⟫_ℝ

theorem cone_margin {z : ComplexPoints k} (hz : z ∈ tube k) :
    ∃ δ : ℝ, 0 < δ ∧ Margin (imaginary z) δ := by
  let S := sphere (0 : Bundle k) 1 ∩ jointCone k
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right (cone_closed k)
  have hu : ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ S, δ ≤ ⟪imaginary z,ξ⟫_ℝ := by
    by_cases h : S.Nonempty
    · obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn h
        (show ContinuousOn (fun ξ => ⟪imaginary z,ξ⟫_ℝ) S from
          (continuous_const.inner continuous_id).continuousOn)
      refine ⟨_,strict_pair hz hx.2 ?_,fun _ hi => hm hi⟩
      have he := hx.1
      rintro rfl
      simp at he
    exact ⟨1,one_pos,fun ξ hξ => (h ⟨ξ,hξ⟩).elim⟩
  obtain ⟨δ,hδ,hm⟩ := hu
  refine ⟨δ,hδ,fun ξ hξ => ?_⟩
  by_cases he : ξ = 0
  · simp [he]
  have hp := norm_pos_iff.mpr he
  have ht : ‖ξ‖⁻¹ • ξ ∈ S := by
    refine ⟨?_,cone_smul hξ (by positivity)⟩
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have hx := hm _ ht
  rwa [inner_smul_right,← div_eq_inv_mul,le_div_iff₀ hp] at hx

lemma imaginary_continuous (k : ℕ) : Continuous (imaginary (k:=k)) := by
  unfold imaginary
  fun_prop

end ChargeLimit.Tubes
