import WordDensity

/-! # Energy continuity of a charge given only on compact words -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory} (hw : IsWightman T) {Ω : T.domain}
local notation "V" => T.compactWordDomain Ω
include hw

theorem compact_graph_sequence (hΩ : (Ω:T.H) = T.vacuum) (x : T.domain) :
    ∃ f : ℕ → V, Tendsto (fun n => ((f n).val:T.H)) atTop (𝓝 (x:T.H)) ∧
      ∀ μ, Tendsto (fun n => T.momentum μ (f n).val) atTop (𝓝 (T.momentum μ x)) := by
  obtain ⟨f,hf,hu,hp⟩ := hw.compact_momentum_core hΩ x
  exact ⟨fun n => ⟨f n,hf n⟩,hu,hp⟩

theorem compact_energy_cauchy (α : Fin 2) (Q : V →ₗ[ℂ] V)
    (he : ∀ v : V, ‖((Q v).val:T.H)‖^2 ≤
      (2 * ∑ μ, sigma μ α α * ⟪(v.val:T.H),T.momentum μ v.val⟫_ℂ : ℂ).re)
    {x : T.domain} {f : ℕ → V}
    (hu : Tendsto (fun n => ((f n).val:T.H)) atTop (𝓝 (x:T.H)))
    (hp : ∀ μ, Tendsto (fun n => T.momentum μ (f n).val) atTop (𝓝 (T.momentum μ x))) :
    CauchySeq (fun n => ((Q (f n)).val:T.H)) := by
  let d (n : ℕ × ℕ) := f n.1 - f n.2
  have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hd₀ : Tendsto (fun n => ((d n).val:T.H)) atTop (𝓝 0) := by
    have h := (hu.comp h₁).sub (hu.comp h₂)
    rw [sub_self] at h
    exact h
  have hd₁ (μ) : Tendsto (fun n => T.momentum μ (d n).val) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ × ℕ => hw.momentumMap μ ((f n.1).val - (f n.2).val)) atTop (𝓝 0)
    simp only [map_sub]
    have h := ((hp μ).comp h₁).sub ((hp μ).comp h₂)
    rw [sub_self] at h
    exact h
  have hr := (Complex.continuous_re.tendsto _).comp
    (show Tendsto (fun n => 2 * ∑ μ, sigma μ α α *
      ⟪((d n).val:T.H),T.momentum μ (d n).val⟫_ℂ)
      atTop (𝓝 (2 * ∑ μ, sigma μ α α * ⟪(0:T.H),(0:T.H)⟫_ℂ)) from
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun μ _ =>
        tendsto_const_nhds.mul (hd₀.inner (hd₁ μ))))
  simp only [inner_zero_right,mul_zero,Finset.sum_const_zero,Complex.zero_re] at hr
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun n => sq_nonneg ‖((Q (d n)).val:T.H)‖) (fun n => he (d n))
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,d,map_sub,
    Submodule.coe_sub] using hh.sqrt

end
end Paper.IsWightman
