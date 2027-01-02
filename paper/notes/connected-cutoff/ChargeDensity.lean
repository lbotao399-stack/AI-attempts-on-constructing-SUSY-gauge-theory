import JointGraph

/-! Only a diagonal energy estimate on the smaller subspace is needed.
Adjointness identifies the graph limits on the original Wightman domain. -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

private theorem norm_cauchy {u : ℕ → T.H} {b : ℕ × ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n : ℕ × ℕ, ‖u n.1 - u n.2‖^2 ≤ b n) : CauchySeq u := by
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have he := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n : ℕ × ℕ => sq_nonneg ‖u n.1 - u n.2‖) hu
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

variable (hw : IsWightman T)
include hw

theorem charges_converge {Q R : T.domain →ₗ[ℂ] T.H}
    (ha : ∀ x y : T.domain, ⟪R x,(y:T.H)⟫_ℂ = ⟪(x:T.H),Q y⟫_ℂ)
    {f : ℕ → T.domain} {x : T.domain}
    (hf : Tendsto (fun n => (f n:T.H)) atTop (𝓝 (x:T.H)))
    (hq : CauchySeq (fun n => Q (f n))) (hr : CauchySeq (fun n => R (f n))) :
    Tendsto (fun n => Q (f n)) atTop (𝓝 (Q x)) ∧
    Tendsto (fun n => R (f n)) atTop (𝓝 (R x)) := by
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hq
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hr
  have ey : y = Q x := by
    apply hw.dense_domain.eq_of_inner_right ℂ
    intro v hv
    rw [show ⟪v,Q x⟫_ℂ = _ from (ha ⟨v,hv⟩ x).symm]
    exact tendsto_nhds_unique
      ((tendsto_const_nhds (x:=v) |>.inner (𝕜:=ℂ) hy).congr
        fun n => (ha ⟨v,hv⟩ (f n)).symm)
      (tendsto_const_nhds.inner hf)
  have ez : z = R x := by
    apply hw.dense_domain.eq_of_inner_left ℂ
    intro v hv
    rw [show ⟪R x,v⟫_ℂ = _ from ha x ⟨v,hv⟩]
    exact tendsto_nhds_unique
      ((hz.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=v))).congr fun n => ha (f n) ⟨v,hv⟩)
      (hf.inner tendsto_const_nhds)
  exact ⟨ey ▸ hy,ez ▸ hz⟩

set_option maxHeartbeats 900000 in
/-- A Hilbert-dense invariant subspace is a joint core once the mixed
diagonal identity (or only its upper bound) holds there. -/
theorem charge_core_of_energy (E : Submodule ℂ T.domain)
    (hd : Dense (↑(E.map T.domain.subtype) : Set T.H))
    (ht : ∀ a x, x ∈ E → hw.translate a x ∈ E)
    {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
    (ha : ∀ α (x y : T.domain), ⟪Qstar α x,(y:T.H)⟫_ℂ = ⟪(x:T.H),Q α y⟫_ℂ)
    (he : ∀ α (y : T.domain), y ∈ E →
      ‖Qstar α y‖^2 + ‖Q α y‖^2 ≤
        (2 * ∑ μ, sigma μ α α * ⟪(y:T.H),T.momentum μ y⟫_ℂ : ℂ).re) :
    ChargeCore Q Qstar E := by
  intro x
  obtain ⟨f,hf,hu,hp⟩ := hw.momentum_core E hd ht x
  have hc (α : Fin 2) : Tendsto (fun n => Q α (f n)) atTop (𝓝 (Q α x)) ∧
      Tendsto (fun n => Qstar α (f n)) atTop (𝓝 (Qstar α x)) := by
    let d (n : ℕ × ℕ) := f n.1 - f n.2
    have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    have hd₀ : Tendsto (fun n => (d n:T.H)) atTop (𝓝 0) := by
      have h := (hu.comp h₁).sub (hu.comp h₂)
      rw [sub_self] at h
      exact h
    have hd₁ (μ) : Tendsto (fun n => T.momentum μ (d n)) atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ × ℕ => hw.momentumMap μ (f n.1 - f n.2)) atTop (𝓝 0)
      simp only [map_sub]
      have h := ((hp μ).comp h₁).sub ((hp μ).comp h₂)
      rw [sub_self] at h
      exact h
    let b (n : ℕ × ℕ) := (2 * ∑ μ, sigma μ α α * ⟪(d n:T.H),T.momentum μ (d n)⟫_ℂ : ℂ).re
    have hb : Tendsto b atTop (𝓝 0) := by
      have hlim : Tendsto
          (fun n => 2 * ∑ μ, sigma μ α α * ⟪(d n:T.H),T.momentum μ (d n)⟫_ℂ)
          atTop (𝓝 (2 * ∑ μ, sigma μ α α * ⟪(0:T.H),(0:T.H)⟫_ℂ)) :=
        tendsto_const_nhds.mul (tendsto_finsetSum _ fun μ _ =>
          tendsto_const_nhds.mul (hd₀.inner (hd₁ μ)))
      have hr := (Complex.continuous_re.tendsto _).comp hlim
      simp only [inner_zero_right,mul_zero,Finset.sum_const_zero,Complex.zero_re] at hr
      exact hr
    have hn (n : ℕ × ℕ) : ‖Qstar α (f n.1) - Qstar α (f n.2)‖^2 +
        ‖Q α (f n.1) - Q α (f n.2)‖^2 ≤ b n := by
      rw [← map_sub,← map_sub]
      exact he α (d n) (E.sub_mem (hf _) (hf _))
    exact hw.charges_converge (ha α) hu
      (norm_cauchy (T:=T) hb fun n => le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hn n))
      (norm_cauchy (T:=T) hb fun n => le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hn n))
  exact ⟨f,hf,hu,fun α => (hc α).1,fun α => (hc α).2,hp⟩

theorem charge_core_of_mixed (E : Submodule ℂ T.domain)
    (hd : Dense (↑(E.map T.domain.subtype) : Set T.H))
    (ht : ∀ a x, x ∈ E → hw.translate a x ∈ E)
    {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
    (ha : ∀ α (x y : T.domain), ⟪Qstar α x,(y:T.H)⟫_ℂ = ⟪(x:T.H),Q α y⟫_ℂ)
    (hm : ∀ α β (ψ χ : T.domain), ψ ∈ E → χ ∈ E →
      ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
        2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) :
    ChargeCore Q Qstar E := by
  apply hw.charge_core_of_energy E hd ht ha
  intro α y hy
  rw [← hm α α y y hy hy,Complex.add_re]
  exact le_of_eq (congrArg₂ (· + ·) (norm_sq_eq_re_inner (𝕜:=ℂ) _) (norm_sq_eq_re_inner (𝕜:=ℂ) _))

end
end Paper.IsWightman
