import ChargeLimit.OneFieldPart

/-! Restrict the differentiable core to an invariant subspace. Closedness supplies derivative membership without any assumption of invariance under the generators. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.OneField
open Spectral
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D E : Submodule ℂ H} {R : Spectral.Rep H} {C : R.Core D}

open Complex
variable (C : R.Core D) (h : Stable R E) (i : E ≤ D)

def incl (i : E ≤ D) : withinCore E →ₗ[ℂ] D where
  toFun v := ⟨v.val.val,i v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include h in
lemma momentum_mem (μ : Fin 4) (v : withinCore E) :
    C.P μ (incl i v) ∈ E.topologicalClosure := by
  have he : I • C.P μ (incl i v) ∈ E.topologicalClosure := by
    apply E.isClosed_topologicalClosure.mem_of_tendsto (C.diff μ (incl i v)).tendsto_slope_zero
    exact Eventually.of_forall fun _ => E.topologicalClosure.smul_mem _ (E.le_topologicalClosure
      (E.sub_mem (h _ _ v.property) (h _ _ v.property)))
  have hf := E.topologicalClosure.smul_mem (-I) he
  rwa [smul_smul,neg_mul,I_mul_I,neg_neg,one_smul] at hf

def momentum (μ : Fin 4) (h : Stable R E) : withinCore E →ₗ[ℂ] E.topologicalClosure :=
  ((C.P μ).comp (incl i)).codRestrict _ (momentum_mem C h i μ)

def restrict (h : Stable R E) (i : E ≤ D) :
    h.closure.restrict.Core (withinCore E) where
  dense := within_dense E
  stable x v := h x _ v.property
  P μ := momentum C i μ h
  diff μ v := by
    rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_subtype_rng]
    exact (C.diff μ (incl i v)).tendsto_slope_zero

lemma restricted_pair (μ : Fin 4) (v : withinCore E) :
    ⟪(v:E.topologicalClosure),(restrict C h i).P μ v⟫_ℂ =
      ⟪(incl i v:H),C.P μ (incl i v)⟫_ℂ := rfl

end ChargeLimit.OneField
