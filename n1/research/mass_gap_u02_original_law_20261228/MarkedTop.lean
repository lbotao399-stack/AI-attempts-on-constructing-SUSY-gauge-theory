import XuGap.MarkedDerivative

/-!
# The shear identity at top degree, including vanishing pair number
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K P : Type*} [Fintype I] [DecidableEq I]

theorem variation_berezin (W : ℂ → (I → I) → ℂ) (d : (I → I) → ℂ)
    (h : ∀ g, HasDerivAt (fun t => W t g) (d g) 0) :
    HasDerivAt (fun t => berezinTop (W t)) (berezinTop d) 0 :=
  HasDerivAt.sum (A := fun g : Perm I => fun t => permutationWeight g * W t g)
    (fun g _ => (h g).const_mul _)

theorem berezinTop_add (F G : (I → I) → ℂ) :
    berezinTop (fun g => F g + G g) = berezinTop F + berezinTop G := by
  simp only [berezinTop,mul_add,Finset.sum_add_distrib]

theorem berezinTop_scale (b : ℂ) (F : (I → I) → ℂ) :
    berezinTop (fun g => b * F g) = b * berezinTop F := by
  simp only [berezinTop,Finset.mul_sum,mul_left_comm b]

theorem berezinTop_sum [Fintype K] (F : K → (I → I) → ℂ) :
    berezinTop (fun g => ∑ i, F i g) = ∑ i, berezinTop (F i) := by
  simp only [berezinTop,Finset.mul_sum]
  rw [Finset.sum_comm]

variable [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]

def markedTop (e : (K ⊕ Paired P) ≃ I) (A D : CBlock I) (B : Matrix K I ℂ) (p : P) : ℂ :=
  berezinTop (markedWord e A D B p) / pairFactor P

theorem variation_top_aux (e : (K ⊕ Paired P) ≃ I) (A D : CBlock I) (B : Matrix K I ℂ)
    (b : K → ℂ) (u : I → ℂ) :
    HasDerivAt (fun t : ℂ => sourceTop e (A + t • D) (B + t • vecMulVec b u))
      ((∑ j, b j * sourceTop e A (B.updateRow j u)) + ∑ p, markedTop e A D B p) 0 := by
  let F (j : K) (g : I → I) := b j * sourceWord e A (B.updateRow j u) g
  have h := (variation_berezin
    (fun t => sourceWord e (A + t • D) (B + t • vecMulVec b u))
    (fun g => (∑ j, F j g) + ∑ p, markedWord e A D B p g)
    (variation_word e A D B b u)).div_const (pairFactor P)
  rw [berezinTop_add,berezinTop_sum F,berezinTop_sum (markedWord e A D B),
    add_div,Finset.sum_div,Finset.sum_div] at h
  simpa only [F,berezinTop_scale,mul_div_assoc,sourceTop,markedTop] using h

theorem sourceTop_shear_identity (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (ha : Aᵀ = -A)
    (B : Matrix K I ℂ) (v u : I → ℂ) :
    (∑ p, markedTop e A (exteriorPair u (v ᵥ* A)) B p) =
      sourceTop e A B * (u ⬝ᵥ v) - ∑ j, (B *ᵥ v) j * sourceTop e A (B.updateRow j u) := by
  have h := variation_top_aux e A (exteriorPair u (v ᵥ* A)) B (B *ᵥ v) u
  have he (t : ℂ) :
      sourceTop e (A + t • exteriorPair u (v ᵥ* A)) (B + t • vecMulVec (B *ᵥ v) u) =
        sourceTop e A B * (1 + t * (u ⬝ᵥ v)) := by
    rw [← sourceShear_skew A ha,← sourceShear_rows,sourceTop_change,sourceShear_det]
  simp_rw [he] at h
  have h' := ((((hasDerivAt_id' (0 : ℂ)).mul_const (u ⬝ᵥ v)).const_add 1).const_mul
    (sourceTop e A B))
  rw [one_mul] at h'
  exact eq_sub_of_add_eq' (h.unique h')

end XuGap

#print axioms XuGap.variation_berezin
#print axioms XuGap.berezinTop_add
#print axioms XuGap.berezinTop_scale
#print axioms XuGap.berezinTop_sum
#print axioms XuGap.variation_top_aux
#print axioms XuGap.sourceTop_shear_identity
