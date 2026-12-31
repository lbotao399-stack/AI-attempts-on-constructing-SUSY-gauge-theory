import TargetReconstruction.Cutoff.Nodes
import D4Bridge.TestComplete

/-! Banach–Steinhaus for Schwartz functions supported in a fixed closed set. -/

namespace TargetReconstruction
open Filter Paper
open scoped Topology SchwartzMap Uniformity
noncomputable section

namespace CutoffProof

def supported (K : Set Space) : Submodule ℂ Test where
  carrier := {f | ∀ x ∉ K, f x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    simp [hf x hx, hg x hx]
  smul_mem' := by
    intro c f hf x hx
    simp [hf x hx]

lemma mem_supported {K : Set Space} (hK : IsClosed K) (f : Test) :
    f ∈ supported K ↔ tsupport f ⊆ K := by
  change (∀ x ∉ K, f x = 0) ↔ closure (Function.support f) ⊆ K
  rw [← Function.support_subset_iff']
  exact ⟨fun h => closure_minimal h hK, fun h => subset_closure.trans h⟩

lemma closed_supported (K : Set Space) : IsClosed (supported K : Set Test) := by
  change IsClosed {f : Test | ∀ x ∉ K, f x = 0}
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact (SchwartzMap.toBoundedContinuousFunctionCLM ℂ Space ℂ).continuous.eval_const x

end CutoffProof
open CutoffProof

theorem slotNode : SlotNode := by
  intro K hK T hT g f hg hf hgf
  let X := supported K
  letI := XuGap.NativeSchwartz.test_complete Space
  letI : CompleteSpace X := (closed_supported K).completeSpace_coe
  letI : IsUniformAddGroup X := inferInstanceAs (IsUniformAddGroup X.toAddSubgroup)
  letI : (𝓤 Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  letI : (𝓤 X).IsCountablyGenerated :=
    inferInstanceAs (𝓤 ↥(X : Set Test)).IsCountablyGenerated
  let S (n : ℕ) := (T n).comp X.subtypeL
  have heq : UniformEquicontinuous (fun n x => S n x) := by
    refine (norm_withSeminorms ℂ ℂ).banach_steinhaus (𝓕 := S) ?_
    intro _ x
    obtain ⟨z, hz⟩ := hT x ((mem_supported hK x).mp x.property)
    exact hz.norm.bddAbove_range
  let u : X := ⟨f, (mem_supported hK f).mpr hf⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := Metric.equicontinuousAt_iff_right.mp (heq.equicontinuous u) ε hε
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [hg, hgf.eventually h] with n hn hdist
  rw [dist_zero_right, ← dist_eq_norm, dist_comm]
  exact hdist ⟨g n, (mem_supported hK _).mpr hn⟩ rfl n

end
end TargetReconstruction
