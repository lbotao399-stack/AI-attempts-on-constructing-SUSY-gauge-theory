import ColumnTwist.Types

/-! Track a reserve in doubled weight without truncating natural subtraction at zero. Empty words are allowed only in suffixes preceded by a surviving factor. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

def room (a : Bool) (d k : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, (l ≠ [] ∨ a = true) ∧
    wordWeight l + k ≤ d ∧ P = word l}

theorem raw_room (d : ℕ) : room false d 0 = rawDim d := by
  simp [room,rawDim]

theorem room_mono {d k e j : ℕ} {a : Bool} (h : d+j ≤ e+k) :
    room a d k ≤ room a e j := by
  apply Submodule.span_mono
  rintro _ ⟨l,t,r,rfl⟩
  exact ⟨l,t,by omega,rfl⟩

theorem prepend {p : Factor} {a : Bool} {d k : ℕ} {x : Raw}
    (h : x ∈ room true d k) : FreeAlgebra.ι ℂ p * x ∈ room a (p.1.weight+d) k := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,_,e,rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨p::l,Or.inl (by simp),?_,(word_cons p l).symm⟩
    change p.1.weight + wordWeight l + k ≤ _
    omega
  | zero => simp
  | add x y _ _ u v => rw [mul_add]; exact Submodule.add_mem _ u v
  | smul c x _ u => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ u

theorem room_word (l : List Factor) {a : Bool} (h : l ≠ [] ∨ a = true) :
    word l ∈ room a (wordWeight l) 0 :=
  Submodule.subset_span ⟨l,h,le_rfl,rfl⟩

end ColumnTwist

#print axioms ColumnTwist.raw_room
#print axioms ColumnTwist.room_mono
#print axioms ColumnTwist.prepend
#print axioms ColumnTwist.room_word
