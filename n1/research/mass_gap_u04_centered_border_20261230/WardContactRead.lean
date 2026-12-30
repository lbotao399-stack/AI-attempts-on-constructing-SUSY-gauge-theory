import XuGap.WardContactAction
import XuGap.ExteriorEquation

/-!
# Identification of the literal draft Berezin map on the entire free algebra
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Measured
namespace XuGap.WardContact

theorem even_sign (k : ℕ) (he : Even k) :
    Complex.I ^ k * reversal ℂ k = 1 := by
  obtain ⟨a,rfl⟩ := he
  induction a with
  | zero => simp [reversal]
  | succ a ih =>
    rw [show a+1+(a+1) = a+a+1+1 by omega,reversal,reversal_step,
      show a+a+1+1 = (a+a)+2 by omega,pow_add Complex.I,Complex.I_sq,
      mul_neg_one,neg_mul_neg,ih]

variable {n : ℕ} [NeZero n] (U : Config n) (m : ℝ)

theorem ordinary_word (l : List (Slot n)) :
    LatticeGap.berezin U m (letters l) = fieldWord U m l.length (delta ∘ l.get) := by
  rw [LatticeGap.berezin,LinearMap.comp_apply]
  change Finsupp.linearCombination ℂ _ (coding n (letters l)) = _
  rw [coding_word]
  change Finsupp.linearCombination ℂ _ (Finsupp.single (FreeMonoid.ofList l) 1) = _
  rw [Finsupp.linearCombination_single,one_smul,FreeMonoid.toList_ofList]
  rfl

theorem on_letters (l : List (Slot n)) :
    fieldKet U m (acting n (letters l)) = LatticeGap.berezin U m (letters l) := by
  rw [ordinary_word,acting_word,Sea.right_order,List.length_map,smul_smul,map_smul,
    smul_eq_mul]
  have he : ((l.map delta).map gen).prod = blade (delta ∘ l.get) := by
    rw [blade,ExteriorAlgebra.ιMulti_apply]
    change _ = (List.ofFn (gen ∘ (delta ∘ l.get))).prod
    rw [← List.map_ofFn,← List.map_ofFn,List.ofFn_get]
  rw [he,field_read]
  rcases Nat.even_or_odd l.length with h | h
  · rw [even_sign _ h,one_mul]
  · rw [field_odd h,mul_zero]

theorem berezin_action :
    LatticeGap.berezin U m = (fieldKet U m).comp (acting n) :=
  reading_ext fun l => (on_letters U m l).symm

#print axioms XuGap.WardContact.even_sign
#print axioms XuGap.WardContact.ordinary_word
#print axioms XuGap.WardContact.on_letters
#print axioms XuGap.WardContact.berezin_action

end XuGap.WardContact
