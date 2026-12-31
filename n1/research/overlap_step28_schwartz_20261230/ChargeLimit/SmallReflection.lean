import ChargeLimit.ObservationSampler

/-! An exact countable reflection test, retaining the whole
finite Gram form including complex coefficients and mixed lengths.
Only convergence is needed for the countability step. -/
noncomputable section
open Paper Filter Set
open scoped ComplexOrder ComplexConjugate
namespace ChargeLimit.Reflection
open Ordered Physical Observation Tubes
variable {L : Regulators} {u v : Word}

lemma combine {ι : Type} (s : Finset ι) (c : ι → ℂ) (F : ι → Data → ℂ)
    (h : ∀ i ∈ s, F i ∈ combinations) :
    (fun D => ∑ i ∈ s, c i * F i D) ∈ combinations := by
  have he : (fun D => ∑ i ∈ s, c i * F i D) = ∑ i ∈ s, c i • F i := by
    funext D
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ fun i hi => combinations.smul_mem _ (h i hi)

lemma entry_mem (hu : Bands u) (hv : Bands v) (ha : Apart u v) :
    (fun D => osEntry D u v) ∈ combinations := by
  induction u generalizing v with
  | nil =>
    let l := fun i => (v.get i).1
    have hh := combinations.smul_mem (factor l)⁻¹ (ordered_mem l hv.ordered)
    simp only [osEntry,euclideanWord,div_eq_inv_mul]
    exact hh
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    exact combine Finset.univ (conjugation l) (fun j D => osEntry D u ((j,reflect f)::v))
      (fun j _ => ih hu.tail (hv.prepend ha (compact_head hu.compact) j) (ha.next hu j))

def grams : Set (Data → ℂ) :=
  {F | ∃ (ι : Type) (s : Finset ι) (u : ι → Word) (a : ι → ℂ),
    (∀ i ∈ s, Past (u i)) ∧ F = fun D => form s u a (osEntry D)}

theorem grams_mem : grams ⊆ combinations := by
  rintro _ ⟨ι,s,w,a,hw,rfl⟩
  have h (i) (hi : i ∈ s) :
      (fun D => ∑ j ∈ s, conj (a i) * a j * osEntry D (w i) (w j)) ∈ combinations :=
    combine s (fun j => conj (a i) * a j) (fun j D => osEntry D (w i) (w j))
      fun j hj => entry_mem (hw i hi).bands (hw j hj).bands ((hw i hi).apart (hw j hj))
  have he := (combine s (fun _ => 1)
    (fun i D => ∑ j ∈ s, conj (a i) * a j * osEntry D (w i) (w j)) h)
  simp only [one_mul] at he
  exact he

def CountedReflection (L : Regulators) : Prop :=
  ∀ F ∈ selected grams, NearlyPositive (fun n => F (raw L n))

theorem selected_grams : (selected grams).Countable ∧ selected grams ⊆ grams :=
  ⟨selected_countable _,selected_subset _⟩

theorem counted_reflection_iff (hc : L.Converges) :
    CountedReflection L ↔ AsymptoticReflection L := by
  rw [CountedReflection,selected_iff grams_mem hc,limit_reflection_iff hc]
  constructor
  · exact fun h ι s u a hu => h _ ⟨ι,s,u,a,hu,rfl⟩
  rintro h _ ⟨ι,s,u,a,hu,rfl⟩
  exact h s u a hu

end ChargeLimit.Reflection
