import XuGap.TensorWindow

/-!
# Enlarging a finite list of fields to whole tensor copies

Take the union of the supports in the algebraic basis and then all the
components of every copy met by that union.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {B₀ : TensorBasis V} {m : ℕ}

variable (B₀)

theorem TensorBasis.whole (s : Finset B₀.L.copy) :
    ∃ m, ∃ A : TensorWindow B₀ m, ∀ k, A.keep k ↔ k ∈ s := by
  let t : Finset B₀.L.indices := s.sigma fun _ => Finset.univ
  let e := (Fintype.equivFin t).symm
  let f : Fin (Fintype.card t) ↪ B₀.L.indices :=
    ⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h)⟩
  have k : ∀ j : B₀.L.indices, j.1 ∈ s ↔ j ∈ range f := by
    intro j
    have ht : j ∈ t ↔ j.1 ∈ s := by simp [t,Finset.mem_sigma]
    rw [← ht]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := e.surjective ⟨j,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    rintro ⟨i,rfl⟩
    exact (e i).property
  exact ⟨_,⟨(· ∈ s),f,k⟩,fun _ => Iff.rfl⟩

variable {B₀} in
def TensorWindow.covers (A : TensorWindow B₀ m) (v : V) := A.restore (A.read v) = v

theorem TensorBasis.cover (s : Finset V) :
    ∃ m, ∃ A : TensorWindow B₀ m, ∀ v ∈ s, A.covers v := by
  let copies (v : V) := (B₀.basis.repr v).support.image Sigma.fst
  obtain ⟨m,A,h⟩ := B₀.whole (s.biUnion copies)
  refine ⟨m,A,fun v hv => ?_⟩
  rw [TensorWindow.covers,A.restore_read,← B₀.decompose v,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have ok := (h j.1).mpr (Finset.mem_biUnion.mpr
    ⟨v,hv,Finset.mem_image_of_mem Sigma.fst hj⟩)
  rw [map_smul,B₀.central_basis,TensorWindow.mask,if_pos ok,one_smul]

variable {B₀} in
theorem TensorWindow.covers_span (A : TensorWindow B₀ m) (s : Finset V)
    (h : ∀ v ∈ s, A.covers v) {v : V} (hv : v ∈ Submodule.span ℂ (s : Set V)) : A.covers v := by
  unfold covers at *
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul c _ _ hx => rw [map_smul,map_smul,hx]

#print axioms XuGap.TensorBasis.whole
#print axioms XuGap.TensorBasis.cover
#print axioms XuGap.TensorWindow.covers_span

end XuGap
