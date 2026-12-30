import XuGap.CommonFieldsInput

/-!
# Word basis of the actual lattice observable algebra
-/

noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardContact

variable {n : ℕ}

def letters (l : List (Slot n)) : LatticeGap.Obs n :=
  (l.map (FreeAlgebra.ι ℂ)).prod

def coding (n : ℕ) :
    LatticeGap.Obs n ≃ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid (Slot n)) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

theorem coding_one (j : Slot n) :
    coding n (FreeAlgebra.ι ℂ j) = MonoidAlgebra.single (FreeMonoid.of j) 1 := by
  change FreeAlgebra.lift ℂ (fun i => (MonoidAlgebra.of ℂ (FreeMonoid (Slot n)))
    (FreeMonoid.of i)) (FreeAlgebra.ι ℂ j) = _
  rw [FreeAlgebra.lift_ι_apply]
  rfl

theorem coding_word (l : List (Slot n)) :
    coding n (letters l) = MonoidAlgebra.single (FreeMonoid.ofList l) 1 := by
  induction l with
  | nil =>
    rw [letters,List.map_nil,List.prod_nil,map_one]
    rfl
  | cons i l ih =>
    rw [letters,List.map_cons,List.prod_cons,map_mul,coding_one,← letters,ih,
      MonoidAlgebra.single_mul_single,one_mul,FreeMonoid.ofList_cons]

theorem reading_ext {T S : LatticeGap.Obs n →ₗ[ℂ] ℂ}
    (h : ∀ l : List (Slot n), T (letters l) = S (letters l)) : T = S := by
  apply LinearMap.ext
  intro f
  obtain ⟨z,rfl⟩ := (coding n).symm.surjective f
  change FreeMonoid (Slot n) →₀ ℂ at z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | single j c =>
    have he : (Finsupp.single j c : MonoidAlgebra ℂ (FreeMonoid (Slot n))) =
        c • coding n (letters j.toList) := by
      rw [coding_word,FreeMonoid.ofList_toList]
      change _ = c • (Finsupp.single j (1:ℂ) : FreeMonoid (Slot n) →₀ ℂ)
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,AlgEquiv.symm_apply_apply,map_smul,map_smul,h]

#print axioms XuGap.WardContact.letters
#print axioms XuGap.WardContact.coding
#print axioms XuGap.WardContact.coding_one
#print axioms XuGap.WardContact.coding_word
#print axioms XuGap.WardContact.reading_ext

end XuGap.WardContact
