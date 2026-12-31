import ChargeLimit.VacuumMaps
import Mathlib.Analysis.Normed.Operator.Banach

/-! The projected row bound is automatic if the aggregate domain
contains the invariant subspace. More generally, membership in
each of the relevant Hilbert adjoint domains suffices. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T)

def Defined : Prop :=
  ∀ (w : Word) (x : Fixed W), ∃ y, Image (reverseProduct T w) x y

theorem defined_iff : Defined W ↔ Nonempty (Family W) := by
  refine ⟨?_,fun ⟨F⟩ w x => ⟨_,F.image w x⟩⟩
  intro h
  choose f hf using h
  let A (w : Word) : Fixed W →ₗ[ℂ] T.H := {
    toFun := f w
    map_add' := fun x y => by
      apply Image.unique W (hf w _)
      intro p
      rw [inner_add_left,hf w x p,hf w y p,Submodule.coe_add,inner_add_left]
    map_smul' := fun z x => by
      apply Image.unique W (hf w _)
      intro p
      rw [RingHom.id_apply,inner_smul_left,hf w x p,Submodule.coe_smul,inner_smul_left]
  }
  have hc (w : Word) : Continuous (A w) := by
    apply LinearMap.continuous_of_seq_closed_graph
    intro u x y hu hy
    have ht : Tendsto (fun n => (u n:T.H)) atTop (𝓝 (x:T.H)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hu
    have he : Image (reverseProduct T w) x y := by
      intro p
      exact tendsto_nhds_unique (hy.inner tendsto_const_nhds)
        ((ht.inner (tendsto_const_nhds (x:=(reverseProduct T w p:T.H)))).congr'
          (Eventually.of_forall fun n => (hf w _ p).symm))
    exact Image.unique W he (hf w x)
  exact ⟨⟨fun w => ⟨A w,hc w⟩,hf⟩⟩

theorem defined_of_domain (h : Fixed W ≤ T.domain) : Defined W := by
  intro w x
  let p : T.domain := ⟨x,h x.property⟩
  exact ⟨_,(product_adj (kinBase W) w).symm p⟩

lemma of_rows (h : BoundedRows W) : VacuumBounds (vacuumNumber (kinBase W)) := by
  intro w
  obtain ⟨C,hC,hc⟩ := h w
  refine ⟨C,hC,fun v => ?_⟩
  have ht := pow_le_pow_left₀ (norm_nonneg _) (hc (domainEval (kinBase W) v)) 2
  rw [all_projections W,square_eval W]
  rw [mul_pow,← back_eval,domainEval_val,domainEval_val] at ht
  exact ht

theorem bounds_of_domain (h : Fixed W ≤ T.domain) :
    VacuumBounds (vacuumNumber (kinBase W)) :=
  of_rows W ((family_iff W).mp ((defined_iff W).mp (defined_of_domain W h)))

end ChargeLimit.Vacua
