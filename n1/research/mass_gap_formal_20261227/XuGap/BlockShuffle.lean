import XuGap.OrderedPfaffian

/-!
# The exact multiplicity of the block pairing

If the quadratic form only pairs coordinates within each two-slot
block, a contributing permutation permutes the blocks and independently
orders each pair. Every such permutation has the same signed contribution.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {P : Type*}

def blockShuffle (a : Perm P × (P → Perm (Fin 2))) : Perm (Paired P) :=
  (prodCongrRight a.2).trans (prodCongrLeft (fun _ => a.1))

theorem blockShuffle_apply (a : Perm P × (P → Perm (Fin 2))) (p : P) (i : Fin 2) :
    blockShuffle a (p,i) = (a.1 p, a.2 p i) := rfl

theorem blockShuffle_injective : Function.Injective (blockShuffle (P := P)) := by
  intro a b h
  have ha (p : P) (i : Fin 2) : (a.1 p, a.2 p i) = (b.1 p, b.2 p i) :=
    congrArg (fun e : Perm (Paired P) => e (p,i)) h
  apply Prod.ext
  · exact Equiv.ext fun p => congrArg Prod.fst (ha p 0)
  · funext p
    exact Equiv.ext fun i => congrArg Prod.snd (ha p i)

variable [Fintype P] [DecidableEq P]

def pairedCharge (c : P → ℂ) : CBlock (Paired P) :=
  of fun x y => if x.1 = y.1 then c x.1 * skewTwo x.2 y.2 else 0

theorem blockShuffle_complete {c : P → ℂ} (σ : Perm (Paired P))
    (h : pairingWord (pairedCharge c) σ ≠ 0) :
    ∃ a, blockShuffle a = σ := by
  let f := fun p => (σ (p,0)).1
  let g := fun p i => (σ (p,i)).2
  have h₀ (p : P) : (σ (p,0)).1 = (σ (p,1)).1 := by
    have hn := Finset.prod_ne_zero_iff.mp h p (Finset.mem_univ p)
    by_contra hh
    exact hn (if_neg hh)
  have hp (p : P) (i : Fin 2) : (σ (p,i)).1 = f p := by
    fin_cases i
    · rfl
    · exact (h₀ p).symm
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨⟨q,i⟩, he⟩ := σ.surjective (p,0)
    exact ⟨q, (hp q i).symm.trans (congrArg Prod.fst he)⟩
  have hg (p : P) : Function.Injective (g p) := by
    intro i j hij
    have he : σ (p,i) = σ (p,j) := Prod.ext ((hp p i).trans (hp p j).symm) hij
    exact congrArg Prod.snd (σ.injective he)
  let π := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  let d := fun p => Equiv.ofBijective (g p) (hg p).bijective_of_finite
  refine ⟨(π,d), ?_⟩
  apply Equiv.ext
  rintro ⟨p,i⟩
  exact Prod.ext (hp p i).symm rfl

theorem blockShuffle_sign (a : Perm P × (P → Perm (Fin 2))) :
    Perm.sign (blockShuffle a) = ∏ p, Perm.sign (a.2 p) := by
  rw [blockShuffle, Perm.sign_trans, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight,
    Fin.prod_univ_two, Int.units_mul_self, one_mul]

theorem blockShuffle_weight (a : Perm P × (P → Perm (Fin 2))) :
    permutationWeight (blockShuffle a) = ∏ p, permutationWeight (a.2 p) := by
  simp only [permutationWeight, blockShuffle_sign, Units.coe_prod, Int.cast_prod]

theorem skewTwo_permutation (σ : Perm (Fin 2)) :
    skewTwo (σ 0) (σ 1) = permutationWeight σ := by
  have hn := σ.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have h : σ = 1 ∨ σ = swap 0 1 := by
    by_cases h₀ : σ 0 = 0
    · have h₁ : σ 1 = 1 := by omega
      left
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
    · have h₀' : σ 0 = 1 := by omega
      have h₁ : σ 1 = 0 := by omega
      right
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h₀'.trans (swap_apply_left _ _).symm
      · exact h₁.trans (swap_apply_right _ _).symm
  rcases h with rfl|rfl
  · simp [skewTwo, permutationWeight]
  · simp [skewTwo, permutationWeight, Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]


theorem blockShuffle_term (c : P → ℂ) (a : Perm P × (P → Perm (Fin 2))) :
    permutationWeight (blockShuffle a) * pairingWord (pairedCharge c) (blockShuffle a) =
      ∏ p, c p := by
  simp only [pairingWord, blockShuffle_apply, pairedCharge, of_apply, if_true,
    skewTwo_permutation, Finset.prod_mul_distrib, ← blockShuffle_weight]
  rw [mul_left_comm, permutationWeight_square, mul_one]
  exact Equiv.prod_comp a.1 c

theorem orderedPf_pairedCharge (c : P → ℂ) :
    orderedPf (pairedCharge c) = ∏ p, c p := by
  have he : berezinTop (pairingWord (pairedCharge c)) =
      ∑ _a : Perm P × (P → Perm (Fin 2)), ∏ p, c p := by
    symm
    apply Finset.sum_bij_ne_zero (fun a _ _ => blockShuffle a)
    · exact fun _ _ _ => Finset.mem_univ _
    · exact fun _ _ _ _ _ _ h => blockShuffle_injective h
    · intro σ _ hn
      obtain ⟨a,rfl⟩ := blockShuffle_complete σ (right_ne_zero_of_mul hn)
      exact ⟨a, Finset.mem_univ _, by rw [← blockShuffle_term c a]; exact hn, rfl⟩
    · exact fun a _ _ => (blockShuffle_term c a).symm
  rw [orderedPf, he, div_eq_iff (pairFactor_nonzero P), Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat,
    pairFactor]
  ring

end XuGap

#print axioms XuGap.blockShuffle_apply
#print axioms XuGap.blockShuffle_injective
#print axioms XuGap.blockShuffle_complete
#print axioms XuGap.blockShuffle_sign
#print axioms XuGap.blockShuffle_weight
#print axioms XuGap.skewTwo_permutation
#print axioms XuGap.blockShuffle_term
#print axioms XuGap.orderedPf_pairedCharge
