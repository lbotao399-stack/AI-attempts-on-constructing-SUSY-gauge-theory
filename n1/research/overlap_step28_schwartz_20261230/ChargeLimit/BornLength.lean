import ChargeLimit.GramSamples

/-! Word spaces graded by exact length for comparing data at one
order without lower-order assumptions. A generator is a smeared word
on *every* theory, with the same profiles and labels throughout. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Physical
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}

def homogeneous (n : ℕ) : Submodule ℂ Moment.Family :=
  Submodule.span ℂ {A | ∃ w : Word, CompactWord w ∧ w.length = n ∧ A = fun R => product R w}

lemma ho_word {u : Word} (hu : CompactWord u) :
    (fun R => product R u) ∈ homogeneous u.length :=
  Submodule.subset_span ⟨u,hu,rfl,rfl⟩

lemma ho_le (n : ℕ) : homogeneous n ≤ words n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl,rfl⟩
  exact word hu le_rfl

lemma ho_field (l : Paper.Field) (hf : HasCompactSupport (⇑f)) :
    (fun R => R.field l f) ∈ homogeneous 1 := by
  have hu : CompactWord [(l,f)] := by simpa [CompactWord] using hf
  simpa [product] using ho_word hu

lemma ho_sum {ι : Type*} (s : Finset ι) {F : ι → Moment.Family}
    (h : ∀ i ∈ s, F i ∈ homogeneous n) :
    (fun T => ∑ i ∈ s, F i T) ∈ homogeneous n := by
  simp_rw [← Finset.sum_apply]
  exact (homogeneous n).sum_mem h

lemma ho_mul (h : A ∈ homogeneous m) (g : B ∈ homogeneous n) :
    A * B ∈ homogeneous (m+n) := by
  induction h using Submodule.span_induction with
  | zero => rw [zero_mul]; exact (homogeneous _).zero_mem
  | add _ _ _ _ hx hy => rw [add_mul]; exact (homogeneous _).add_mem hx hy
  | smul z _ _ hx => rw [smul_mul_assoc]; exact (homogeneous _).smul_mem z hx
  | mem _ h =>
    obtain ⟨u,hu,rfl,rfl⟩ := h
    induction g using Submodule.span_induction with
    | zero => rw [mul_zero]; exact (homogeneous _).zero_mem
    | add _ _ _ _ hx hy => rw [mul_add]; exact (homogeneous _).add_mem hx hy
    | smul z _ _ hx => rw [mul_smul_comm]; exact (homogeneous _).smul_mem z hx
    | mem _ h =>
      obtain ⟨v,hv,rfl,rfl⟩ := h
      rw [← List.length_append,show (fun T => product T u) * (fun T => product T v) =
        (fun T => product T (u++v)) from funext fun T => (product_append T u v).symm]
      exact ho_word (Moment.append hu hv)

end ChargeLimit.Born
