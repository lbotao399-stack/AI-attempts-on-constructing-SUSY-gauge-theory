import XuGap.SourceShear
import XuGap.SourceLinearity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Differentiate the finite source word before taking the top coefficient

One mark is a change of one occurrence of the quadratic form.
A row replacement stays at its original ordered index.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K P : Type*} [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]

theorem variation_product (f d : K → ℂ) :
    HasDerivAt (fun t : ℂ => ∏ i, (f i + t * d i))
      (∑ i, d i * ∏ j ∈ Finset.univ.erase i, f j) 0 := by
  have h (i : K) : HasDerivAt (fun t : ℂ => f i + t * d i) (d i) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℂ)).mul_const (d i)).const_add (f i))
  simpa only [smul_eq_mul,zero_mul,mul_zero,add_zero,mul_comm] using
    (HasDerivAt.finset_prod (u := Finset.univ) (f := fun i t => f i + t * d i)
      (f' := d) (fun i _ => h i))

theorem variation_linear (B : Matrix K I ℂ) (b : K → ℂ) (u : I → ℂ) (g : K → I) :
    HasDerivAt (fun t : ℂ => linearWord (B + t • vecMulVec b u) g)
      (∑ j, b j * linearWord (B.updateRow j u) g) 0 := by
  simpa only [linearWord_update,mul_assoc] using
    variation_product (fun i => B i (g i)) (fun i => b i * u (g i))

def pairMark (A D : CBlock I) (p : P) (g : Paired P → I) : ℂ :=
  D (g (p,0)) (g (p,1)) *
    ∏ q ∈ Finset.univ.erase p, A (g (q,0)) (g (q,1))

def markedWord (e : (K ⊕ Paired P) ≃ I) (A D : CBlock I) (B : Matrix K I ℂ)
    (p : P) (g : I → I) : ℂ :=
  linearWord B (fun k => g (e (.inl k))) * pairMark A D p (fun q => g (e (.inr q)))

theorem variation_pair (A D : CBlock I) (g : Paired P → I) :
    HasDerivAt (fun t : ℂ => pairingWord (A + t • D) g) (∑ p, pairMark A D p g) 0 :=
  variation_product (fun p => A (g (p,0)) (g (p,1))) (fun p => D (g (p,0)) (g (p,1)))

theorem variation_word (e : (K ⊕ Paired P) ≃ I) (A D : CBlock I) (B : Matrix K I ℂ)
    (b : K → ℂ) (u : I → ℂ) (g : I → I) :
    HasDerivAt (fun t : ℂ => sourceWord e (A + t • D) (B + t • vecMulVec b u) g)
      ((∑ j, b j * sourceWord e A (B.updateRow j u) g) + ∑ p, markedWord e A D B p g) 0 := by
  have h := (variation_linear B b u (fun i => g (e (.inl i)))).mul
    (variation_pair A D (fun q => g (e (.inr q))))
  simpa only [zero_smul,add_zero,Finset.sum_mul,Finset.mul_sum,mul_assoc,sourceWord,markedWord]
    using h

end XuGap

#print axioms XuGap.variation_product
#print axioms XuGap.variation_linear
#print axioms XuGap.variation_pair
#print axioms XuGap.variation_word
