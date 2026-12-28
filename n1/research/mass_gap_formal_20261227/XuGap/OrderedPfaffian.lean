import XuGap.BerezinTop

/-!
# Polynomial Pfaffian with one fixed Berezin orientation

A pair label and a two-valued slot label parametrize all coordinates.
The sum is over all permutations before accounting for the internal
order of each pair and the permutation of the pairs themselves.
-/

noncomputable section
open Matrix Equiv
open scoped ComplexConjugate
namespace XuGap

variable {P I : Type*}

abbrev Paired (P : Type*) := P × Fin 2

def pairAssignment (P I : Type*) : (Paired P → I) ≃ (P → I × I) where
  toFun f p := (f (p,0), f (p,1))
  invFun f a := if a.2 = 0 then (f a.1).1 else (f a.1).2
  left_inv f := by
    funext ⟨p,i⟩
    fin_cases i <;> rfl
  right_inv f := by
    funext p
    rfl

variable [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

def pairingWord (A : CBlock I) (g : Paired P → I) : ℂ :=
  ∏ p : P, A (g (p,0)) (g (p,1))

def pairFactor (P : Type*) [Fintype P] : ℂ :=
  2 ^ Fintype.card P * (Nat.factorial (Fintype.card P) : ℂ)

def orderedPf (A : CBlock (Paired P)) : ℂ :=
  berezinTop (pairingWord A) / pairFactor P

theorem pairFactor_nonzero (P : Type*) [Fintype P] : pairFactor P ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num))
    (by exact_mod_cast (Nat.factorial_pos (Fintype.card P)).ne')

omit [DecidableEq I] in
theorem pair_contraction (A Y : CBlock I) (a b : I) :
    (Yᵀ * A * Y) a b = ∑ z : I × I, A z.1 z.2 * (Y z.1 a * Y z.2 b) := by
  rw [mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq I] in
theorem pairingWord_pull (A Y : CBlock I) (g : Paired P → I) :
    pairingWord (Yᵀ * A * Y) g =
      ∑ f : Paired P → I, pairingWord A f * ∏ i, Y (f i) (g i) := by
  unfold pairingWord
  simp only [pair_contraction, Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (pairAssignment P I)
  intro f
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  simp only [Fin.prod_univ_two]
  rfl

theorem orderedPf_congruence (A Y : CBlock (Paired P)) :
    orderedPf (Yᵀ * A * Y) = orderedPf A * Y.det := by
  have h : pairingWord (Yᵀ * A * Y) = pullSlots (pairingWord A) Y :=
    funext (pairingWord_pull A Y)
  rw [orderedPf, h, berezinTop_pull, orderedPf, div_mul_eq_mul_div]

theorem orderedPf_conj (A : CBlock (Paired P)) :
    conj (orderedPf A) = orderedPf (barBlock A) := by
  simp only [orderedPf, map_div₀, berezinTop_conj, pairingWord, map_prod, pairFactor,
    map_mul, map_pow, map_ofNat, map_natCast, barBlock, Matrix.map_apply]
  rfl

theorem orderedPf_continuous : Continuous (orderedPf (P := P)) := by
  apply Continuous.div_const
  refine berezinTop_continuous (fun A => pairingWord A) ?_
  intro g
  apply continuous_finset_prod
  intro p _
  exact (continuous_apply _).comp (continuous_apply _)

end XuGap

#print axioms XuGap.pairFactor_nonzero
#print axioms XuGap.pair_contraction
#print axioms XuGap.pairingWord_pull
#print axioms XuGap.orderedPf_congruence
#print axioms XuGap.orderedPf_conj
#print axioms XuGap.orderedPf_continuous
