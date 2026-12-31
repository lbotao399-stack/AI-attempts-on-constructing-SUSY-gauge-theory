import SectorGap.JetShape

/-!
# Extend single-factor shape information to the full algebra

This covers ordinary algebra automorphisms and the order reversal
in the antilinear time reflection.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Jets

def extent (m : List Mark) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, l.map mark = m ∧ P = word l}

theorem extent_atom {p : Factor} {m : Mark} (h : mark p = m) :
    FreeAlgebra.ι ℂ p ∈ extent [m] :=
  Submodule.subset_span ⟨[p],by simp [h],(word_one p).symm⟩

theorem extent_mul {m n : List Mark} {P Q : Raw} (a : P ∈ extent m) (b : Q ∈ extent n) :
    P*Q ∈ extent (m ++ n) := by
  have h := Submodule.mul_mem_mul a b
  unfold extent at h
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_,⟨l,rfl,rfl⟩,_,⟨u,rfl,rfl⟩,rfl⟩
  exact ⟨l ++ u,List.map_append,(word_append l u).symm⟩

theorem extent_level (m : List Mark) : extent m ≤ level (m.map Prod.fst).sum := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,rfl,rfl⟩
  simp only [List.map_map]
  exact word_level l

theorem extent_slice {m : List Mark} (h : orderedMarks m) :
    extent m ≤ slice (m.map Prod.fst).sum := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,rfl,rfl⟩
  exact Submodule.subset_span ⟨l,by rw [List.map_map]; rfl,(grouped_iff l).mp h,rfl⟩

def sequence (rev : Bool) (e : Axes) (l : List Factor) :=
  if rev then (l.map (rename e)).reverse else l.map (rename e)

def join (rev : Bool) (P Q : Raw) := if rev then Q * P else P * Q

variable {σ : ℂ →+* ℂ} {T : Raw →ₛₗ[σ] Raw} {rev : Bool} {e : Axes}

structure LetterAction (T : Raw →ₛₗ[σ] Raw) (rev : Bool) (e : Axes) : Prop where
  one : T 1 = 1
  mul : ∀ P Q, T (P * Q) = join rev (T P) (T Q)
  atom : ∀ p : Factor, T (FreeAlgebra.ι ℂ p) ∈ extent [rename e p]

theorem LetterAction.word_image (h : LetterAction T rev e) (l : List Factor) :
    T (word l) ∈ extent (sequence rev e l) := by
  induction l with
  | nil =>
    rw [word_nil,h.one]
    exact Submodule.subset_span ⟨[],by simp [sequence],rfl⟩
  | cons p l ih =>
    rw [word_cons,h.mul]
    cases rev
    · have b := extent_mul (h.atom p) ih
      simp only [sequence,join,Bool.false_eq_true,if_false,List.map_cons,List.cons_append,List.nil_append] at b ⊢
      exact b
    · have b := extent_mul ih (h.atom p)
      simp only [sequence,if_true,List.map_cons,List.reverse_cons,join] at b ⊢
      exact b

theorem seqWeight (rev : Bool) (e : Axes) (l : List Factor) :
    ((sequence rev e l).map Prod.fst).sum = wordWeight l := by
  cases rev <;> simp [sequence,List.map_reverse,List.sum_reverse,wordWeight,Function.comp_def,rename]

theorem LetterAction.level (h : LetterAction T rev e) (k : ℕ) (P : Raw) (a : P ∈ level k) :
    T P ∈ level k := by
  unfold Jets.level at a
  induction a using Submodule.span_induction with
  | mem Q b =>
    obtain ⟨l,rfl,rfl⟩ := b
    exact seqWeight rev e l ▸ extent_level _ (h.word_image l)
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ u v => rw [map_add]; exact add_mem u v
  | smul c P _ u => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ u

theorem LetterAction.slice (h : LetterAction T rev e) (k : ℕ) (P : Raw) (a : P ∈ slice k) :
    T P ∈ slice k := by
  unfold Jets.slice at a
  induction a using Submodule.span_induction with
  | mem Q b =>
    obtain ⟨l,rfl,d,rfl⟩ := b
    have s : orderedMarks (sequence rev e l) := by
      cases rev
      · exact renamed e d
      · exact reversed (renamed e d)
    exact seqWeight rev e l ▸ extent_slice s (h.word_image l)
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ u v => rw [map_add]; exact add_mem u v
  | smul c P _ u => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ u

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.LetterAction.word_image
#print axioms SectorGap.LocalOrder.Jets.LetterAction.level
#print axioms SectorGap.LocalOrder.Jets.LetterAction.slice
