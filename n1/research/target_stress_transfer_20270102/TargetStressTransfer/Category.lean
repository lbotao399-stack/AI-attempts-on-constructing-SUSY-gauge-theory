import GoT.Defs
import D4Bridge.TestComplete

/-! Uniform vanishing on every fixed compact test space follows from eventual exact vanishing at each individual test. The family of vector readings can be uncountable. -/

namespace TargetStressTransfer
open Filter Topology GoT
noncomputable section
open scoped Uniformity SchwartzMap

/-- The closed subspace with prescribed support, as in Cutoff.Slot. -/
def confined (K : Set E4) : Submodule ℂ GoT.Test where
  carrier := {g | ∀ x ∉ K, g x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g a b x hx
    simp [a x hx,b x hx]
  smul_mem' := by
    intro c f a x hx
    simp [a x hx]

theorem confined_closed (K : Set E4) :
    IsClosed (confined K : Set GoT.Test) := by
  change IsClosed {f : GoT.Test | ∀ x ∉ K, f x = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ E4 ℂ).continuous.eval_const x)
    continuous_const

theorem uniform_on_compact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {I : Type*} (A : ∀ R : ℝ, 0 < R → I → GoT.Test →L[ℂ] V)
    (event : ∀ g : GoT.Test, HasCompactSupport g →
      ∀ᶠ R : ℝ in atTop, ∀ p i, A R p i g = 0)
    {K : Set E4} (c : IsCompact K) :
    ∀ᶠ R : ℝ in atTop, ∀ p i (g : GoT.Test), tsupport g ⊆ K → A R p i g = 0 := by
  let X := confined K
  letI := XuGap.NativeSchwartz.test_complete E4
  letI : CompleteSpace X := (confined_closed K).completeSpace_coe
  letI : IsUniformAddGroup X := inferInstanceAs (IsUniformAddGroup X.toAddSubgroup)
  letI : (𝓤 GoT.Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  letI : (𝓤 X).IsCountablyGenerated :=
    inferInstanceAs (𝓤 ↥(X : Set GoT.Test)).IsCountablyGenerated
  let F (n : ℕ) : Set X := {g | ∀ R : ℝ, n ≤ R → ∀ p i, A R p i g.val = 0}
  have closed (n : ℕ) : IsClosed (F n) := by
    simp only [F, Set.setOf_forall]
    exact isClosed_iInter fun R => isClosed_iInter fun _ => isClosed_iInter fun p =>
      isClosed_iInter fun i => isClosed_eq
        ((A R p i).continuous.comp continuous_subtype_val) continuous_const
  have cover : ⋃ n, F n = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    have sub : Function.support ⇑g.val ⊆ K :=
      Function.support_subset_iff'.mpr g.property
    obtain ⟨r,l⟩ := eventually_atTop.1 (event g.val
      (HasCompactSupport.of_support_subset_isCompact c sub))
    obtain ⟨n,h⟩ := exists_nat_ge r
    exact Set.mem_iUnion.mpr ⟨n,fun R t => l R (h.trans t)⟩
  obtain ⟨n,w,q⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  filter_upwards [eventually_ge_atTop (n : ℝ)] with R hR p i g hg
  let u : X := ⟨g,Function.support_subset_iff'.mp (subset_closure.trans hg)⟩
  have a : Continuous (fun z : ℂ => w + z • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have b : ∀ᶠ z : ℂ in 𝓝[≠] 0, w + z • u ∈ F n := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact a.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using q))
  obtain ⟨z,t,hz⟩ := (b.and self_mem_nhdsWithin).exists
  have e := t R hR p i
  change A R p i (w.val + z • g) = 0 at e
  have eq : A R p i w.val = 0 := (show w ∈ F n from interior_subset q) R hR p i
  rw [map_add,map_smul,eq,zero_add] at e
  exact (smul_eq_zero.mp e).resolve_left hz

end
end TargetStressTransfer

#print axioms TargetStressTransfer.confined
#print axioms TargetStressTransfer.confined_closed
#print axioms TargetStressTransfer.uniform_on_compact
