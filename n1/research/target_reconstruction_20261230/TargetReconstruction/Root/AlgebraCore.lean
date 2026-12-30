import TargetReconstruction.Root.Nodes
import TargetReconstruction.TargetLabels.Wightman
import TargetReconstruction.Restriction
import TargetReconstruction.Derivative

set_option linter.unusedSectionVars false

namespace TargetReconstruction.Algebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

/-- The algebraic span of words. -/
abbrev Core (T : Theory V) := ↥(T.words Set.univ)

/-- The inclusion of words in Hilbert space. -/
def ev (T : Theory V) : Core T →ₗ[ℂ] T.H := T.domain.subtype.comp (T.words Set.univ).subtype

/-- The inclusion is injective. -/
theorem ev_inj : Function.Injective (ev T) := fun _ _ h => Subtype.ext (Subtype.ext h)

/-- The vacuum belongs to the core. -/
def vac (W : Wightman o T) : Core T :=
  ⟨⟨T.vacuum,W.vacuum_mem⟩, Submodule.subset_span ⟨[],_,rfl,fun _ _ => trivial,rfl⟩⟩

/-- A field preserves the span of words. -/
theorem field_mem (v : V) (f : Test) (x : T.domain) (hx : x ∈ T.words Set.univ) :
    T.field v f x ∈ T.words Set.univ := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,Ω,hΩ,_,rfl⟩ := h
    exact Submodule.subset_span ⟨(v,f)::l,Ω,hΩ,fun _ _ => trivial,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- The induced field operator on words. -/
def phi (T : Theory V) (v : V) (f : Test) : Module.End ℂ (Core T) :=
  (T.field v f).restrict (field_mem v f)

/-- A linear identity on words follows by adjoining fields to the vacuum. -/
theorem induction_core (W : Wightman o T) {p : Core T → Prop}
    (hv : p (vac W)) (hf : ∀ v f x, p x → p (phi T v f x))
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (c : ℂ) x, p x → p (c • x)) (x : Core T) : p x := by
  rcases x with ⟨x,hx⟩
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,Ω,hΩ,_,rfl⟩ := h
    suffices ∀ l, ∃ y : Core T, y.val = T.word l Ω ∧ p y by
      obtain ⟨y,hy,hp⟩ := this l
      exact (congrArg p (Subtype.ext hy : y = ⟨T.word l Ω,Submodule.subset_span ⟨l,Ω,hΩ,fun _ _ => trivial,rfl⟩⟩)).mp hp
    intro l
    induction l with
    | nil => exact ⟨vac W,Subtype.ext hΩ.symm,hv⟩
    | cons e l ih =>
      obtain ⟨y,hy,hp⟩ := ih
      exact ⟨phi T e.1 e.2 y,congrArg (T.field e.1 e.2) hy,hf _ _ _ hp⟩
  | zero => exact hz
  | add _ _ _ _ h k => exact ha _ _ h k
  | smul c _ _ h => exact hs c _ h

/-- Word vectors are dense in Hilbert space. -/
theorem dense (W : Wightman o T) : DenseRange (ev T) := by
  apply W.cyclic.mono
  change _ ≤ LinearMap.range (ev T)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact ⟨⟨_,Submodule.subset_span ⟨l,_,rfl,fun _ _ => trivial,rfl⟩⟩,rfl⟩

/-- Each Poincaré transformation preserves words. -/
theorem moved (W : Wightman o T) (a : Space) (A : SL2) (x : Core T) :
    ∃ y : Core T, T.poincare a A (ev T x) = ev T y := by
  obtain ⟨B,hB⟩ := Restrict.exists_conj A
  induction x using induction_core W with
  | hv => exact ⟨vac W,W.vacuum_invariant a A⟩
  | hf v f x ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨g,hg⟩ := Restrict.exists_moved a A f
    exact ⟨phi T (o.rot (A,B) v) g y,W.covariant a A B v f g x.val y.val hB hg hy⟩
  | hz => exact ⟨0, by simp⟩
  | ha _ _ h k =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := k
    exact ⟨x+y, by simp only [map_add,hx,hy]⟩
  | hs c _ h =>
    obtain ⟨x,hx⟩ := h
    exact ⟨c • x, by simp only [map_smul,hx]⟩

/-- The adjoint field can be moved to the left by conjugating the adjoint identity. -/
theorem adj (W : Wightman o T) (v : V) (f g : Test) (hg : ∀ x, g x = conj (f x))
    (ψ χ : T.domain) :
    ⟪(T.field (o.star v) g ψ : T.H), χ⟫_ℂ = ⟪(ψ:T.H), T.field v f χ⟫_ℂ := by
  simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (W.adjoint v f g χ ψ hg).symm

end
end TargetReconstruction.Algebra
