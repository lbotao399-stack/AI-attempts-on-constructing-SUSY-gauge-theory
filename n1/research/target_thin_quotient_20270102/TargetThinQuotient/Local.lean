import TargetThinQuotient.Spanning

/-! Separate the actual column errors before taking the quotient. Equations have exact lower readings, and the one-insertion comparison may choose its own vector in each cell. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I J I₁ I₂ B E : Type} [Fintype I] [Fintype J] [Fintype I₁] [Fintype I₂]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Submodule ℂ E} {v : I → B} {u : I₁ → B} {n : I₂ → B}
  {K P D δ κ : ℝ}
def modulo (S : Submodule ℂ E) (x : E) (κ : ℝ) : Prop :=
  ∃ y ∈ S, ‖x - y‖ ≤ κ

theorem modulo_bound {x : E} (h : modulo S x κ) : ‖S.mkQ x‖ ≤ κ := by
  obtain ⟨y,t,b⟩ := h
  have k : S.mkQ y = 0 := by rwa [← LinearMap.mem_ker,Submodule.ker_mkQ]
  have a : ‖S.mkQ (x-y)‖ ≤ κ := (Submodule.Quotient.norm_mk_le _ _).trans b
  rwa [map_sub,k,sub_zero] at a

def comparison (S : Submodule ℂ E) (u : I₁ → B) (n : I₂ → B)
    (T : B →ₗ[ℂ] E) (z : E) (δ κ P D : ℝ) : Prop :=
  (∀ i, ∃ e, ‖e‖ ≤ δ ∧ modulo S (T (u i + e)) κ) ∧
  (∀ i, ∃ e, ‖e‖ ≤ δ ∧ T (n i + e) ∈ S) ∧
  ∃ y, ‖y‖ ≤ P * D ∧ modulo S (z - T y) (κ * D)

def projectMap (S : Submodule ℂ E) (T : B →ₗ[ℂ] E) : B →L[ℂ] (E ⧸ S) :=
  LinearMap.toContinuousLinearMap (S.mkQ.comp T)

omit [Fintype I₁] [Fintype I₂] in
theorem frame {T : B →ₗ[ℂ] E} {z : E}
    (h : comparison S u n T z δ κ P D) (p : 0 ≤ κ) :
    ∀ i, ∃ e, ‖e‖ ≤ δ ∧ ‖projectMap S T (Sum.elim u n i + e)‖ ≤ κ := by
  rintro (i|i)
  · obtain ⟨e,b,r⟩ := h.1 i
    exact ⟨e,b,modulo_bound r⟩
  · obtain ⟨e,b,r⟩ := h.2.1 i
    refine ⟨e,b,?_⟩
    change ‖S.mkQ (T (n i + e))‖ ≤ κ
    have t : S.mkQ (T (n i + e)) = 0 := by rwa [←LinearMap.mem_ker,Submodule.ker_mkQ]
    rwa [t,norm_zero]

end
end TargetThinQuotient

#print axioms TargetThinQuotient.modulo
#print axioms TargetThinQuotient.modulo_bound
#print axioms TargetThinQuotient.comparison
#print axioms TargetThinQuotient.projectMap
#print axioms TargetThinQuotient.frame
