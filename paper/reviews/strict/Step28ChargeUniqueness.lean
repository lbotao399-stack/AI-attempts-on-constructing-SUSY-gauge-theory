import Step28ChargeClosure

namespace Paper
open Filter
open scoped InnerProductSpace Topology SchwartzMap
noncomputable section
set_option simprocs false

/-- Equality of left matrix readings on the literal cyclic dense
domain determines the vector on the whole Hilbert space. -/
theorem actual_dense_reading_unique {T : QuantumTheory} (h : IsWightman T)
    {v w : T.H} (eq : ∀ χ : T.domain, ⟪(χ:T.H),v⟫_ℂ = ⟪(χ:T.H),w⟫_ℂ) : v = w := by
  let S : Set T.H := {χ | ⟪χ,v⟫_ℂ = ⟪χ,w⟫_ℂ}
  have hs : IsClosed S := isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)
  have sub : (T.domain : Set T.H) ⊆ S := fun χ hχ => eq ⟨χ,hχ⟩
  have full := closure_minimal sub hs
  rw [(actual_domain_dense h).closure_eq] at full
  have a : ⟪v-w,v⟫_ℂ = ⟪v-w,w⟫_ℂ := full (Set.mem_univ (v-w))
  have b : ⟪v-w,v-w⟫_ℂ = 0 := by rw [inner_sub_right,a,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp b)

/-- If the actual current coefficients agree, even one shared
admissible charge sequence fixes every charge on the entire common
domain. No strong limit, operator-norm limit or convergence of
arbitrary vectors outside that domain is used. -/
theorem actual_current_charge_unique {T : QuantumTheory} (h : IsWightman T)
    (S R : Supersymmetry T) (z : S.z = R.z) (y : S.y = R.y)
    (a : ℕ → 𝓢(Space,ℂ)) (ha : IsChargeSequence a) :
    S.Q = R.Q ∧ S.Qstar = R.Qstar := by
  have eq : S.Q = R.Q := by
    funext α
    apply LinearMap.ext
    intro χ
    apply actual_dense_reading_unique h
    intro ψ
    have hs := S.charge α a ha ψ χ
    have hr := R.charge α a ha ψ χ
    rw [z,y] at hs
    exact tendsto_nhds_unique hs hr
  refine ⟨eq,?_⟩
  funext α
  apply LinearMap.ext
  intro χ
  apply actual_dense_reading_unique h
  intro ψ
  have a := S.adjoint α χ ψ
  have b := R.adjoint α χ ψ
  rw [eq] at a
  have e := congrArg (starRingEnd ℂ) (a.trans b.symm)
  rw [inner_conj_symm,inner_conj_symm] at e
  exact e

end
end Paper
#print axioms Paper.actual_dense_reading_unique
#print axioms Paper.actual_current_charge_unique
