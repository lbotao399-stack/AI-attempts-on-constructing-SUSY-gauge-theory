import OsSpaceClaim

/-!
# The algebraic quotient is the dense domain of the completion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W : Type} {K : W → W → ℂ}
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem generate {P : (W →₀ ℂ) → Prop} (zero : P 0)
    (add : ∀ u v, P u → P v → P (u+v))
    (scale : ∀ (c : ℂ) u, P u → P (c • u))
    (single : ∀ w, P (atom w)) (u : W →₀ ℂ) : P u := by
  induction u using Finsupp.induction_linear with
  | zero => exact zero
  | add u v i j => exact add u v i j
  | single a c =>
    simpa only [atom,Finsupp.smul_single,smul_eq_mul,mul_one] using scale c _ (single a)

theorem total (q : (W →₀ ℂ) →ₗ[ℂ] H) (d : DenseRange q) :
    Dense ((Submodule.span ℂ (Set.range (fun w => q (atom w)))) : Set H) := by
  intro y
  refine closure_mono ?_ (d y)
  rintro _ ⟨u,rfl⟩
  let M := Submodule.span ℂ (Set.range (fun w => q (atom w)))
  apply generate (P := fun v => q v ∈ M) _ _ _ _ u
  · rw [map_zero]
    exact M.zero_mem
  · intro x y a b
    rw [map_add]
    exact M.add_mem a b
  · intro c x a
    rw [map_smul]
    exact M.smul_mem c a
  · exact fun w => Submodule.subset_span ⟨w,rfl⟩

theorem algebraic (q : V →ₗ[ℂ] H) (f : V → V → ℂ)
    (a : ∀ x y, ⟪q x,q y⟫_ℂ = f x y) :
    ∃ N : Submodule ℂ V, (∀ u, u ∈ N ↔ f u u = 0) ∧
      ∃ j : (V ⧸ N) ≃ₗ[ℂ] LinearMap.range q, ∀ u, (j (Submodule.Quotient.mk u) : H) = q u := by
  refine ⟨LinearMap.ker q,?_,q.quotKerEquivRange,q.quotKerEquivRange_apply_mk⟩
  intro u
  rw [LinearMap.mem_ker,← a,inner_self_eq_zero]

#print axioms OsReflection.generate
#print axioms OsReflection.total
#print axioms OsReflection.algebraic
end OsReflection
