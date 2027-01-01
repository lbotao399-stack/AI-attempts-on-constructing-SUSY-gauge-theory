import SectorGap.JetImage

/-!
# Tensor product of the coefficient metrics

One-factor images can be arbitrary linear combinations of letters.
Taking an inner product removes the corresponding pair of letters
from the same end of both words.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Jets

variable (r : Bool)

theorem join_factor (p q : Factor) (l u : List Factor) :
    pairing (join r (word [p]) (word l)) (join r (word [q]) (word u)) =
      pairing (word [p]) (word [q]) * pairing (word l) (word u) := by
  have a : (l ++ [p] = u ++ [q]) ↔ p = q ∧ l = u := by
    constructor
    · intro e
      obtain ⟨w,t⟩ := List.append_inj' e rfl
      exact ⟨List.cons.inj t |>.1,w⟩
    · rintro ⟨rfl,rfl⟩; rfl
  cases r <;> simp only [join,if_true,Bool.false_eq_true,if_false,← word_append,pair_words,
      List.cons_append,List.nil_append,List.cons.injEq,a,and_true]
    <;> by_cases h : p = q <;> simp [h]

theorem join_add (P Q A : Raw) : join r (P+Q) A = join r P A + join r Q A := by
  cases r <;> simp [join,add_mul,mul_add]

theorem add_join (P Q A : Raw) : join r A (P+Q) = join r A P + join r A Q := by
  cases r <;> simp [join,add_mul,mul_add]

theorem join_smul (c : ℂ) (P A : Raw) : join r (c • P) A = c • join r P A := by
  cases r <;> simp [join,smul_mul_assoc,mul_smul_comm]

theorem smul_join (c : ℂ) (P A : Raw) : join r A (c • P) = c • join r A P := by
  cases r <;> simp [join,smul_mul_assoc,mul_smul_comm]

theorem join_pair (p q : Factor) (P Q : Raw) :
    pairing (join r (word [p]) P) (join r (word [q]) Q) =
      pairing (word [p]) (word [q]) * pairing P Q := by
  induction mem_word P using Submodule.span_induction with
  | mem P e =>
    obtain ⟨l,rfl⟩ := e
    induction mem_word Q using Submodule.span_induction with
    | mem Q f => obtain ⟨u,rfl⟩ := f; exact join_factor r p q l u
    | zero => cases r <;> simp [join]
    | add A B _ _ h k => rw [add_join,map_add,h,k,map_add,mul_add]
    | smul c A _ h => rw [smul_join,map_smul,h,map_smul,mul_smul_comm]
  | zero => cases r <;> simp [join]
  | add A B _ _ h k =>
    rw [add_join,map_add pairing,LinearMap.add_apply,h,k,map_add pairing,LinearMap.add_apply,mul_add]
  | smul c A _ h =>
    rw [smul_join,map_smulₛₗ pairing,LinearMap.smul_apply,h,map_smulₛₗ pairing,LinearMap.smul_apply,
      mul_smul_comm]

theorem tensor {m n : Mark} {X Y : Raw} (a : X ∈ extent [m]) (b : Y ∈ extent [n]) (P Q : Raw) :
    pairing (join r X P) (join r Y Q) = pairing X Y * pairing P Q := by
  unfold extent at a b
  induction a using Submodule.span_induction with
  | mem X e =>
    obtain ⟨l,d,rfl⟩ := e
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length d)
    induction b using Submodule.span_induction with
    | mem Y f =>
      obtain ⟨u,g,rfl⟩ := f
      obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length g)
      exact join_pair r p q P Q
    | zero => cases r <;> simp [join]
    | add A B _ _ h k => rw [join_add,map_add,h,k,map_add,add_mul]
    | smul c A _ h => rw [join_smul,map_smul,h,map_smul,smul_mul_assoc]
  | zero => cases r <;> simp [join]
  | add A B _ _ h k =>
    rw [join_add,map_add pairing,LinearMap.add_apply,h,k,map_add pairing,LinearMap.add_apply,add_mul]
  | smul c A _ h =>
    rw [join_smul,map_smulₛₗ pairing,LinearMap.smul_apply,h,map_smulₛₗ pairing,LinearMap.smul_apply,
      smul_mul_assoc]

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.join_factor
#print axioms SectorGap.LocalOrder.Jets.join_pair
#print axioms SectorGap.LocalOrder.Jets.tensor
