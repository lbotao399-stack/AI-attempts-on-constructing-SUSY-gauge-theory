import Step19MomentumDomain

namespace Paper
open Matrix Complex Filter
open scoped InnerProductSpace Topology
noncomputable section
set_option simprocs false

/-- Actual directional translation momentum is complex linear when
restricted to the literal common domain. -/
def directionalMomentumLinear {T : QuantumTheory} (h : IsWightman T)
    (b : Space) : T.domain →ₗ[ℂ] T.H where
  toFun ψ := T.directionalMomentum b ψ
  map_add' ψ χ := by
    let f : ℝ → T.H := fun t => T.poincare (t • b) 1 ψ
    let g : ℝ → T.H := fun t => T.poincare (t • b) 1 χ
    have hf : HasDerivAt f (deriv f 0) 0 :=
      (translation_hasDerivAt_sum h b ψ).differentiableAt.hasDerivAt
    have hg : HasDerivAt g (deriv g 0) 0 :=
      (translation_hasDerivAt_sum h b χ).differentiableAt.hasDerivAt
    have he : (fun t : ℝ => T.poincare (t • b) 1 (ψ+χ : T.domain)) = fun t => f t+g t :=
      funext fun t => (T.poincare (t • b) 1).map_add ψ χ
    unfold QuantumTheory.directionalMomentum
    rw [he]
    change -I • deriv (f+g) 0 = -I • deriv f 0 + -I • deriv g 0
    rw [(hf.add hg).deriv,smul_add]
  map_smul' z ψ := by
    let f : ℝ → T.H := fun t => T.poincare (t • b) 1 ψ
    have hf : HasDerivAt f (deriv f 0) 0 :=
      (translation_hasDerivAt_sum h b ψ).differentiableAt.hasDerivAt
    have he : (fun t : ℝ => T.poincare (t • b) 1 (z • ψ : T.domain)) = fun t => z • f t :=
      funext fun t => (T.poincare (t • b) 1).map_smul z ψ
    unfold QuantumTheory.directionalMomentum
    rw [he]
    change -I • deriv (z • f) 0 = z • (-I • deriv f 0)
    rw [(hf.const_smul z).deriv,smul_comm]

/-- Sequential zero-graph condition for closability on the actual dense
domain, obtained solely from the just-proved symmetry. This does not
claim essential self-adjointness or joint-spectrum reconstruction. -/
theorem actual_directionalMomentum_closable {T : QuantumTheory} (h : IsWightman T)
    (b : Space) (f : ℕ → T.domain) (v : T.H)
    (hf : Tendsto (fun n => (f n:T.H)) atTop (𝓝 0))
    (hg : Tendsto (fun n => T.directionalMomentum b (f n)) atTop (𝓝 v)) :
    v = 0 := by
  have hor (χ : T.domain) : ⟪v,(χ:T.H)⟫_ℂ = 0 := by
    have h1 : Tendsto (fun n => ⟪T.directionalMomentum b (f n),(χ:T.H)⟫_ℂ)
        atTop (𝓝 ⟪v,(χ:T.H)⟫_ℂ) := hg.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ⟪(f n:T.H),T.directionalMomentum b χ⟫_ℂ)
        atTop (𝓝 0) := by
      simpa only [inner_zero_left] using hf.inner (tendsto_const_nhds (x := T.directionalMomentum b χ))
    have he : (fun n => ⟪T.directionalMomentum b (f n),(χ:T.H)⟫_ℂ) =
        fun n => ⟪(f n:T.H),T.directionalMomentum b χ⟫_ℂ :=
      funext fun n => actual_directionalMomentum_symmetric h b (f n) χ
    rw [he] at h1
    exact tendsto_nhds_unique h1 h2
  let S : Set T.H := {χ | ⟪v,χ⟫_ℂ = 0}
  have hs : IsClosed S := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have sub : (T.domain : Set T.H) ⊆ S := fun χ hχ => hor ⟨χ,hχ⟩
  have full := closure_minimal sub hs
  rw [(actual_domain_dense h).closure_eq] at full
  exact inner_self_eq_zero.mp (full (Set.mem_univ v))

end
end Paper
#print axioms Paper.directionalMomentumLinear
#print axioms Paper.actual_directionalMomentum_closable
