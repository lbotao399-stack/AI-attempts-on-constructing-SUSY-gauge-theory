import XuGap.SourceDerivative

/-!
# Differentiation of moving source rows and a moving quadratic form

No invertibility, skewness or even-rank hypothesis is used. The
scalar parameter can be real (Haar) or complex (polynomial).
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {I K P : Type*} [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]
    {B : 𝕜 → Matrix K I ℂ} {V : Matrix K I ℂ} {A : 𝕜 → CBlock I} {D : CBlock I} {t : 𝕜}

theorem moving_linear (h : ∀ i j, HasDerivAt (fun z => B z i j) (V i j) t)
    (g : K → I) :
    HasDerivAt (fun z => linearWord (B z) g)
      (∑ i, linearWord ((B t).updateRow i (V i)) g) t := by
  simpa only [linearWord_update,smul_eq_mul,mul_comm] using
    (HasDerivAt.finset_prod (u := Finset.univ) (f := fun i z => B z i (g i))
      (f' := fun i => V i (g i)) (fun i _ => h i _))

theorem moving_pair (h : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) t)
    (g : Paired P → I) :
    HasDerivAt (fun z => pairingWord (A z) g) (∑ p, pairMark (A t) D p g) t := by
  simpa only [pairMark,smul_eq_mul,mul_comm] using
    (HasDerivAt.finset_prod (u := Finset.univ)
      (f := fun i z => A z (g (i,0)) (g (i,1)))
      (f' := fun i => D (g (i,0)) (g (i,1))) (fun i _ => h _ _))

theorem moving_word (e : (K ⊕ Paired P) ≃ I)
    (ha : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) t)
    (hb : ∀ i j, HasDerivAt (fun z => B z i j) (V i j) t) (g : I → I) :
    HasDerivAt (fun z => sourceWord e (A z) (B z) g)
      ((∑ i, sourceWord e (A t) ((B t).updateRow i (V i)) g) +
        ∑ p, markedWord e (A t) D (B t) p g) t := by
  simpa only [sourceWord,markedWord,Finset.sum_mul,Finset.mul_sum] using
    (moving_linear hb (fun i => g (e (.inl i)))).mul
      (moving_pair ha (fun q => g (e (.inr q))))

variable [Fintype I] [DecidableEq I]

theorem moving_top (e : (K ⊕ Paired P) ≃ I)
    (ha : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) t)
    (hb : ∀ i j, HasDerivAt (fun z => B z i j) (V i j) t) :
    HasDerivAt (fun z => sourceTop e (A z) (B z))
      ((∑ j, sourceTop e (A t) ((B t).updateRow j (V j))) +
        ∑ p, markedTop e (A t) D (B t) p) t := by
  let W (i : K) := sourceWord e (A t) ((B t).updateRow i (V i))
  let M := markedWord e (A t) D (B t)
  have hd := (HasDerivAt.sum (u := Finset.univ)
    (A := fun g : Perm I => fun z => permutationWeight g * sourceWord e (A z) (B z) g)
    (fun g _ => (moving_word e ha hb g).const_mul (permutationWeight g))).mul_const (pairFactor P)⁻¹
  change HasDerivAt _ (berezinTop (fun g => (∑ i, W i g) + ∑ p, M p g) * (pairFactor P)⁻¹) t at hd
  rw [← div_eq_mul_inv,berezinTop_add,berezinTop_sum W,berezinTop_sum M,
    add_div,Finset.sum_div,Finset.sum_div] at hd
  simp only [sourceTop,markedTop,div_eq_mul_inv]
  simpa only [sourceTop,markedTop,div_eq_mul_inv,W,M,berezinTop] using hd

end XuGap

#print axioms XuGap.moving_linear
#print axioms XuGap.moving_pair
#print axioms XuGap.moving_word
#print axioms XuGap.moving_top
