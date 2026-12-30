import Paper.Split
import Paper.Berezin

/-! # Absolute normalization of the top coefficient

A top word in any order has unit modulus. This gives absolute Fubini,
independently of how Lean orders a sum type. -/

namespace Paper.Berezin
open Matrix Equiv
noncomputable section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma orientation_norm {k r : ℕ} (e : ((Fin k × Bool) ⊕ Fin r) ≃ n) :
    ‖orientation e‖=1 := by
  rw [orientation_sign]
  generalize Perm.sign (_ : Perm n) = s
  rcases Int.units_eq_one_or s with h|h <;> rw [h] <;> norm_num

theorem full_word {l : List n} (h : l.Nodup) (d : l.length=Fintype.card n) :
    ‖berezinOn (Paper.word l)‖=1 := by
  let g := Equiv.ofBijective l.get ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨List.nodup_iff_injective_get.mp h,by rw [Fintype.card_fin,d]⟩)
  have t := orientation_norm ((Equiv.emptySum (Fin 0 × Bool) _).trans g)
  have w : Paper.word l = insertion g := by
    unfold Paper.word insertion
    conv_lhs => rw [← List.ofFn_get l,List.map_ofFn]
    rfl
  rw [w]
  simpa only [orientation,word,List.ofFn_zero,List.prod_nil,one_mul,
    Equiv.trans_apply,Equiv.emptySum_apply_inr] using t

private lemma sum_top :
    ‖berezinOn (subst Split.left (top : Grass n) * subst Split.right (top : Grass m))‖=1 := by
  let l := List.ofFn (Fintype.equivFin n).symm
  let r := List.ofFn (Fintype.equivFin m).symm
  have a : subst (Split.left (m:=m)) (top : Grass n) =
      Paper.word (l.map (Sum.inl : n → n ⊕ m)) := by
    have k (p : n) : subst (Split.left (m:=m)) (gen p) = gen (.inl p : n ⊕ m) := by
      rw [subst_gen]
      simp [Split.left,Fintype.sum_sum_type,Matrix.fromCols,Matrix.one_apply]
    simp [top,Paper.word,map_list_prod,Function.comp_def,l,k]
  have b : subst (Split.right (n:=n)) (top : Grass m) =
      Paper.word (r.map (Sum.inr : m → n ⊕ m)) := by
    have k (p : m) : subst (Split.right (n:=n)) (gen p) = gen (.inr p : n ⊕ m) := by
      rw [subst_gen]
      simp [Split.right,Fintype.sum_sum_type,Matrix.fromCols,Matrix.one_apply]
    simp [top,Paper.word,map_list_prod,Function.comp_def,r,k]
  rw [a,b,← word_append]
  apply full_word
  · refine List.nodup_append.mpr ⟨List.Nodup.map Sum.inl_injective
      (List.nodup_ofFn.mpr (Fintype.equivFin n).symm.injective),
      List.Nodup.map Sum.inr_injective (List.nodup_ofFn.mpr (Fintype.equivFin m).symm.injective),?_⟩
    intro i hi j hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    simp
  · simp [l,r]

/-- Fubini with no denominator or invertibility assumption. -/
theorem product_norm (x : Grass n) (y : Grass m) :
    ‖berezinOn (subst Split.left x * subst Split.right y)‖ =
      ‖berezinOn x‖ * ‖berezinOn y‖ := by
  have h := congrArg norm (Split.product x top y top)
  simpa only [berezin_top,one_mul,mul_one,norm_mul,sum_top] using h

end
end Paper.Berezin
