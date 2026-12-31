import ChargeLimit.Separating

/-! Word length bounds uniform across all sectors. The coefficients of
a word expansion are common to all theories, even if their Hilbert
spaces and domains vary. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Moment

abbrev Family := ∀ T : QuantumTheory, Op T

def words (n : ℕ) : Submodule ℂ Family :=
  Submodule.span ℂ {A | ∃ w : Word, CompactWord w ∧ w.length ≤ n ∧ A = fun T => product T w}

variable {A B : Family} {m n : ℕ} {T : QuantumTheory}

lemma word {w : Word} (hw : CompactWord w) (hn : w.length ≤ n) :
    (fun T => product T w) ∈ words n :=
  Submodule.subset_span ⟨w,hw,hn,rfl⟩

lemma words_mono (hm : m ≤ n) : words m ≤ words n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,hl,rfl⟩
  exact word hw (hl.trans hm)

lemma field (l : Paper.Field) {f : Test} (hf : HasCompactSupport (⇑f)) :
    (fun T => T.field l f) ∈ words 1 := by
  have h : CompactWord [(l,f)] := by simpa [CompactWord] using hf
  have he : (fun T : QuantumTheory => T.field l f) = fun T => product T [(l,f)] := by
    funext T
    simp [product]
  rw [he]
  exact word h (by simp)

lemma append {u v : Word} (hu : CompactWord u) (hv : CompactWord v) :
    CompactWord (u++v) := by
  intro e he
  exact (List.mem_append.mp he).elim (hu e) (hv e)

theorem mul (h : A ∈ words m) (g : B ∈ words n) : A * B ∈ words (m+n) := by
  induction h using Submodule.span_induction with
  | zero => rw [zero_mul]; exact (words _).zero_mem
  | add _ _ _ _ hx hy => rw [add_mul]; exact (words _).add_mem hx hy
  | smul z _ _ hx => rw [smul_mul_assoc]; exact (words _).smul_mem z hx
  | mem _ h =>
    obtain ⟨u,hu,hl,rfl⟩ := h
    induction g using Submodule.span_induction with
    | zero => rw [mul_zero]; exact (words _).zero_mem
    | add _ _ _ _ hx hy => rw [mul_add]; exact (words _).add_mem hx hy
    | smul z _ _ hx => rw [mul_smul_comm]; exact (words _).smul_mem z hx
    | mem _ h =>
      obtain ⟨v,hv,hr,rfl⟩ := h
      have he : (fun T => product T u) * (fun T => product T v) =
          (fun T => product T (u++v)) := funext fun T => (product_append T u v).symm
      rw [he]
      exact word (append hu hv) (by rw [List.length_append]; exact Nat.add_le_add hl hr)

lemma sum {ι : Type*} (s : Finset ι) {A : ι → Family} (h : ∀ i ∈ s, A i ∈ words n) :
    (fun T => ∑ i ∈ s, A i T) ∈ words n := by
  simp_rw [← Finset.sum_apply]
  exact (words n).sum_mem h

lemma dagger_mem (l : Paper.Field) {f : Test} (hf : HasCompactSupport (⇑f)) :
    (fun T => dagger T l f) ∈ words 1 := by
  have hg : HasCompactSupport (⇑(mirror f)) := by
    change IsCompact (tsupport (mirror f))
    rwa [mirror_support]
  unfold dagger
  apply sum
  intro i _
  exact (words _).smul_mem (conjugation l i) (field i hg)

theorem reverse_mem {w : Word} (hw : CompactWord w) :
    (fun T => reverseProduct T w) ∈ words w.length := by
  induction w with
  | nil => exact word (w:=[]) (by simp [CompactWord]) le_rfl
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    exact mul (ih (compact_tail hw)) (dagger_mem l (compact_head hw))

theorem adjoint (h : A ∈ words n) :
    ∃ B ∈ words n, ∀ {T : QuantumTheory}, Kinematics T → Adj (A T) (B T) := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0,(words n).zero_mem,fun _ => Adj.zero _⟩
  | mem _ h =>
    obtain ⟨w,hw,hl,rfl⟩ := h
    exact ⟨_,words_mono hl (reverse_mem hw),fun V => product_adj V w⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨B,hB,eB⟩ := hx
    obtain ⟨C,hC,eC⟩ := hy
    exact ⟨_,(words n).add_mem hB hC,fun V => (eB V).add (eC V)⟩
  | smul z _ _ hx =>
    obtain ⟨B,hB,eB⟩ := hx
    exact ⟨_,(words n).smul_mem (star z) hB,fun V => (eB V).smul z⟩

end ChargeLimit.Physical.Moment
