import SectorGap.ContactLinear

/-!
# Removing a factor with a graded sign

All calculations take place in a free algebra. A contraction removes
exactly one letter. Its sign is the product of the preceding parities.
The recursion also acts on sums of words.
-/

noncomputable section
namespace SectorGap.LocalOrder.Wick
variable {X : Type}

def letters (l : List X) : FreeAlgebra ℂ X := (l.map (FreeAlgebra.ι ℂ)).prod

theorem letters_cons (x : X) (l : List X) :
    letters (x :: l) = FreeAlgebra.ι ℂ x * letters l := rfl

theorem equiv_letters (l : List X) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := X)) (letters l) =
      Finsupp.single (FreeMonoid.ofList l) (1 : ℂ) := by
  induction l with
  | nil => rw [show letters ([] : List X) = 1 from rfl,map_one]; rfl
  | cons x l ih =>
    rw [letters_cons,map_mul,ih]
    have e : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := X))
        (FreeAlgebra.ι ℂ x) = MonoidAlgebra.single (FreeMonoid.of x) (1 : ℂ) := by
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid,MonoidAlgebra.of_apply]
    rw [e]
    erw [MonoidAlgebra.single_mul_single]
    rw [one_mul]
    rfl

def onLists {E : Type} [AddCommMonoid E] [Module ℂ E] (f : List X → E) :
    FreeAlgebra ℂ X →ₗ[ℂ] E :=
  Finsupp.linearCombination ℂ (fun l : FreeMonoid X => f l.toList) ∘ₗ
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := X)).toLinearMap

theorem on_letters {E : Type} [AddCommMonoid E] [Module ℂ E]
    (f : List X → E) (l : List X) : onLists f (letters l) = f l := by
  rw [onLists,LinearMap.comp_apply]
  erw [equiv_letters,Finsupp.linearCombination_single]
  rw [one_smul]
  rfl

theorem spanning (P : FreeAlgebra ℂ X) :
    P ∈ Submodule.span ℂ {Q | ∃ l, Q = letters (X := X) l} := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[],rfl⟩)
  | grade1 x =>
    exact Submodule.subset_span ⟨[x],by simp [letters]⟩
  | mul a b ha hb =>
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    exact ⟨u ++ v,by simp [letters]⟩
  | add a b ha hb => exact add_mem ha hb

def skip (p s : X → ℂ) : List X → FreeAlgebra ℂ X
  | [] => 0
  | x :: l => p x • letters l + s x • (FreeAlgebra.ι ℂ x * skip p s l)

def remove (p s : X → ℂ) := onLists (skip p s)

theorem remove_one (p s : X → ℂ) : remove p s 1 = 0 := on_letters (skip p s) []

theorem remove_cons (p s : X → ℂ) (x : X) (Q : FreeAlgebra ℂ X) :
    remove p s (FreeAlgebra.ι ℂ x * Q) =
      p x • Q + s x • (FreeAlgebra.ι ℂ x * remove p s Q) := by
  induction spanning Q using Submodule.span_induction with
  | mem a h =>
    obtain ⟨l,rfl⟩ := h
    rw [← letters_cons,remove,on_letters,on_letters,skip]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add,mul_add,smul_add,ha,hb]
    abel
  | smul c a _ ha =>
    simp only [map_smul,mul_smul_comm,ha,smul_add]
    rw [smul_comm c (p x),smul_comm c (s x)]

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.on_letters
#print axioms SectorGap.LocalOrder.Wick.spanning
#print axioms SectorGap.LocalOrder.Wick.remove_cons
