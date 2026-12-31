import ChargeLimit.ObservationCodes
import ChargeLimit.LimitReflection

/-! Select a countable family from any class of mixed-length
finite tests. Every selected functional is one of the original
tests, so positivity need only be estimated on that same class. -/
noncomputable section
open Paper Filter Set TopologicalSpace
open scoped Topology ComplexOrder
namespace ChargeLimit.Observation
open Ordered Reflection
variable {D : Data} {L : Regulators} {S : Set (Data → ℂ)}

def samples (S : Set (Data → ℂ)) : Set ↥(eval ⁻¹' S) :=
  letI := code_second
  (exists_countable_dense ↥(eval ⁻¹' S)).choose

lemma samples_countable (S : Set (Data → ℂ)) : (samples S).Countable := by
  letI := code_second
  exact (exists_countable_dense ↥(eval ⁻¹' S)).choose_spec.1

lemma samples_dense (S : Set (Data → ℂ)) : Dense (samples S) := by
  letI := code_second
  exact (exists_countable_dense ↥(eval ⁻¹' S)).choose_spec.2

def selected (S : Set (Data → ℂ)) := (eval ∘ Subtype.val) '' samples S

lemma selected_countable (S : Set (Data → ℂ)) : (selected S).Countable :=
  (samples_countable S).image _

lemma selected_subset (S : Set (Data → ℂ)) : selected S ⊆ S := by
  rintro _ ⟨p,_,rfl⟩
  exact p.property

lemma positive_iff (hS : S ⊆ combinations) (hd : LocalLinear D) :
    (∀ F ∈ selected S, 0 ≤ F D) ↔ ∀ F ∈ S, 0 ≤ F D := by
  constructor
  · intro h F hF
    obtain ⟨c,rfl⟩ := encode (hS hF)
    let U : Set ↥(eval ⁻¹' S) := {p | 0 ≤ eval p.val D}
    have hu : IsClosed U := isClosed_le continuous_const
      ((continuous_eval hd).comp continuous_subtype_val)
    have hs : samples S ⊆ U := fun p hp => h _ ⟨p,hp,rfl⟩
    exact closure_minimal hs hu (samples_dense S ⟨c,hF⟩)
  exact fun h F hf => h F (selected_subset S hf)

theorem tends (hc : L.Converges) {F : Data → ℂ} (h : F ∈ combinations) :
    Tendsto (fun n => F (raw L n)) atTop (𝓝 (F L.table)) := by
  obtain ⟨⟨d,c⟩,rfl⟩ := encode h
  simp only [eval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  exact hc.limit (c i).2.2.1 _ (local_order (c i).2.2.2.2)

theorem selected_iff (hS : S ⊆ combinations) (hc : L.Converges) :
    (∀ F ∈ selected S, NearlyPositive (fun n => F (raw L n))) ↔ ∀ F ∈ S, 0 ≤ F L.table := by
  rw [← positive_iff hS hc.localLinear]
  exact forall_congr' fun F => forall_congr' fun hf =>
    nearly_iff (tends hc (hS (selected_subset S hf)))

end ChargeLimit.Observation
