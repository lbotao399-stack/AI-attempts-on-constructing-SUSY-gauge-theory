import ChargeLimit.BornLength

/-! Exact word length survives the adjoint. Thus a Gram entry uses
precisely the sum of the two lengths. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Physical
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}

lemma ho_dagger (l : Paper.Field) (hf : HasCompactSupport (⇑f)) :
    (fun T => dagger T l f) ∈ homogeneous 1 := by
  have hg : HasCompactSupport (⇑(mirror f)) := by
    change IsCompact (tsupport (mirror f))
    rwa [mirror_support]
  unfold dagger
  apply ho_sum
  exact fun i _ => (homogeneous _).smul_mem (conjugation l i) (ho_field i hg)

lemma ho_reverse {u : Word} (hu : CompactWord u) :
    (fun T => reverseProduct T u) ∈ homogeneous u.length := by
  induction u with
  | nil => exact ho_word (u:=[]) hu
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    exact ho_mul (ih (compact_tail hu)) (ho_dagger l (compact_head hu))

lemma ho_adjoint (h : A ∈ homogeneous n) :
    ∃ B ∈ homogeneous n, ∀ {T : QuantumTheory}, Kinematics T → Adj (A T) (B T) := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0,(homogeneous n).zero_mem,fun _ => Adj.zero _⟩
  | mem _ h =>
    obtain ⟨u,hu,rfl,rfl⟩ := h
    exact ⟨_,ho_reverse hu,fun V => product_adj V u⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨B,hB,eB⟩ := hx
    obtain ⟨C,hC,eC⟩ := hy
    exact ⟨_,(homogeneous n).add_mem hB hC,fun V => (eB V).add (eC V)⟩
  | smul z _ _ hx =>
    obtain ⟨B,hB,eB⟩ := hx
    exact ⟨_,(homogeneous n).smul_mem (star z) hB,fun V => (eB V).smul z⟩

def pair (h : A ∈ homogeneous m) (B : Moment.Family) : Moment.Family :=
  (ho_adjoint h).choose * B

lemma pair_mem (h : A ∈ homogeneous m) (g : B ∈ homogeneous n) :
    pair h B ∈ homogeneous (m+n) :=
  ho_mul (ho_adjoint h).choose_spec.1 g

lemma pair_eq (h : A ∈ homogeneous m) (B : Moment.Family) (V : Kinematics R) :
    value R (pair h B) = ⟪(A R (vacuum V):R.H),(B R (vacuum V):R.H)⟫_ℂ := by
  rw [value_eq V,pair,Pi.mul_apply,Module.End.mul_apply]
  exact (((ho_adjoint h).choose_spec.2 V).symm (vacuum V) (B R (vacuum V))).symm

end ChargeLimit.Born
