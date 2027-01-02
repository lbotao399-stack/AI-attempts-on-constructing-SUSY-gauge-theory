import ChargeSequence

/-! # Uniqueness of the charges from the physical current on the common domain -/
set_option autoImplicit false
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

private theorem charge_domain_dense (h : IsWightman T) : Dense (T.domain : Set T.H) := by
  apply h.cyclic.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact (T.word w ⟨T.vacuum,h.vacuum_mem⟩).property

namespace IsWightman

theorem charge_vector_unique (h : IsWightman T) (f : ℕ → T.domain)
    {v v' : T.H}
    (hv : ∀ ψ : T.domain, Tendsto (fun R => ⟪(ψ:T.H),(f R:T.H)⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),v⟫_ℂ))
    (hv' : ∀ ψ : T.domain, Tendsto (fun R => ⟪(ψ:T.H),(f R:T.H)⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),v'⟫_ℂ)) :
    v = v' := by
  apply (charge_domain_dense h).eq_of_inner_right ℂ
  intro u hu
  exact tendsto_nhds_unique (hv ⟨u,hu⟩) (hv' ⟨u,hu⟩)

end IsWightman

namespace IsWightman

/-- Matrix elements on just one explicit charge sequence determine a
charge vector in H. The vector need not belong to the field domain. -/
theorem charge_limit_unique (h : IsWightman T) {z y : ℂ} {α : Fin 2}
    {χ : T.domain} {v v' : T.H}
    (hv : ∀ ψ : T.domain, Tendsto (fun R => ⟪(ψ:T.H),
      T.supercurrent z y 3 (Fin.castAdd 2 α) (chargeSequence R) χ⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),v⟫_ℂ))
    (hv' : ∀ ψ : T.domain, Tendsto (fun R => ⟪(ψ:T.H),
      T.supercurrent z y 3 (Fin.castAdd 2 α) (chargeSequence R) χ⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),v'⟫_ℂ)) :
    v = v' :=
  h.charge_vector_unique (fun R => T.supercurrent z y 3 (Fin.castAdd 2 α) (chargeSequence R) χ) hv hv'

end IsWightman

namespace IsWightman

/-- Both supercharges and their adjoints are unique once the
coefficients of the physical current agree. -/
theorem charges_unique (h : IsWightman T) (S S' : Supersymmetry T)
    (hz : S.z = S'.z) (hy : S.y = S'.y) :
    S.Q = S'.Q ∧ S.Qstar = S'.Qstar := by
  have hQ : S.Q = S'.Q := by
    funext α
    apply LinearMap.ext
    intro χ
    refine h.charge_limit_unique (α:=α) (χ:=χ) (z:=S'.z) (y:=S'.y) (fun ψ => ?_)
      (fun ψ => S'.charge α _ chargeSequence_isChargeSequence ψ χ)
    simpa only [hz,hy] using S.charge α _ chargeSequence_isChargeSequence ψ χ
  refine ⟨hQ,?_⟩
  funext α
  apply LinearMap.ext
  intro ψ
  apply (charge_domain_dense h).eq_of_inner_left ℂ
  intro v hv
  let χ : T.domain := ⟨v,hv⟩
  change ⟪S.Qstar α ψ,(χ:T.H)⟫_ℂ = ⟪S'.Qstar α ψ,(χ:T.H)⟫_ℂ
  rw [S.adjoint,S'.adjoint,hQ]

end IsWightman

end
end Paper
