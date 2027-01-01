import TargetStressDecay.PhysicalCuts

/-! Every Schwartz multiplier preserves both the actual energy band and its orthogonal complement. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

attribute [local instance] complete

theorem stable_orthogonal (f : GoT.Test) {E : ℝ} {v : H} (h : v ∈ (U.low E)ᗮ) :
    smear U f v ∈ (U.low E)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro w hw
  change ⟪Smear.smear U f v,w⟫_ℂ = 0
  rw [← Smear.fn_symbol,Smear.fn_adjoint U _ (Deriv.cj (𝓕 f)) (fun _ => rfl)]
  exact (Submodule.mem_orthogonal' _ _).mp h _ (stable U (𝓕⁻ (Deriv.cj (𝓕 f))) hw)

theorem smear_commutes (f : GoT.Test) (E : ℝ) :
    band U E * smear U f = smear U f * band U E := by
  ext v
  have h := stable_orthogonal U f ((U.low E).sub_starProjection_mem_orthogonal v)
  have z : band U E (smear U f (v - band U E v)) = 0 :=
    ((U.low E).starProjection_apply_eq_zero_iff).mpr h
  rw [map_sub,map_sub, fix U (stable U _ (mem U _ _))] at z
  exact sub_eq_zero.mp z

theorem closest (E : ℝ) (v w : H) (h : w ∈ U.low E) :
    ‖v - band U E v‖ ≤ ‖v-w‖ := by
  unfold band
  rw [Submodule.starProjection_minimal]
  have b : BddBelow (Set.range (fun x : U.low E => ‖v - (x : H)‖)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    exact norm_nonneg _
  exact ciInf_le b ⟨w,h⟩

theorem band_strong (sp : U.SpectrumIn forwardCone) (v : H) :
    Tendsto (fun E => band U E v) atTop (𝓝 v) := by
  have t := Energy.cut_tendsto U Proof.SymbolBound sp v
  rw [Metric.tendsto_nhds] at t ⊢
  intro ε p
  obtain ⟨n,h⟩ := (t ε p).exists
  filter_upwards [eventually_ge_atTop ((n:ℝ)+1)] with E u
  rw [dist_comm,dist_eq_norm]
  rw [dist_comm,dist_eq_norm] at h
  exact (closest U E _ _ (nest U u (Energy.cut_low U n v))).trans_lt h

end
end TargetStressDecay

#print axioms TargetStressDecay.stable_orthogonal
#print axioms TargetStressDecay.smear_commutes
#print axioms TargetStressDecay.closest
#print axioms TargetStressDecay.band_strong
