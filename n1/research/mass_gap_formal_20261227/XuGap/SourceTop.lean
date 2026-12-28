import XuGap.OrderedPfaffian

/-!
# Unnormalized Grassmann coefficients with ordered insertions

A row of B specifies one linear insertion. The order is sources
first and pairs second. The equivalence e identifies these slots
with the chosen order on the coordinates. A coordinate change acts
on every source row as well as the quadratic form.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K P : Type*} [Fintype I] [Fintype K] [Fintype P]

def linearWord (B : Matrix K I ℂ) (f : K → I) : ℂ :=
  ∏ k, B k (f k)

def sourceWord (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (B : Matrix K I ℂ) (g : I → I) : ℂ :=
  linearWord B (fun k => g (e (Sum.inl k))) *
    pairingWord A (fun p => g (e (Sum.inr p)))

def splitAssignment (e : (K ⊕ Paired P) ≃ I) :
    (I → I) ≃ (K → I) × (Paired P → I) :=
  (e.symm.arrowCongr (Equiv.refl I)).trans (sumArrowEquivProdArrow _ _ _)

variable [DecidableEq I] [DecidableEq K] [DecidableEq P]

def sourceTop (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (B : Matrix K I ℂ) : ℂ :=
  berezinTop (sourceWord e A B) / pairFactor P

omit [DecidableEq I] in
theorem linearWord_pull (B : Matrix K I ℂ) (Y : CBlock I) (g : K → I) :
    linearWord (B * Y) g = ∑ f : K → I, linearWord B f * ∏ k, Y (f k) (g k) := by
  simp only [linearWord, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem sourceWord_pull (e : (K ⊕ Paired P) ≃ I) (A Y : CBlock I) (B : Matrix K I ℂ) :
    sourceWord e (Yᵀ * A * Y) (B * Y) = pullSlots (sourceWord e A B) Y := by
  funext g
  unfold sourceWord pullSlots
  rw [linearWord_pull, pairingWord_pull, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (splitAssignment e)
  intro f
  rw [← Equiv.prod_comp e (fun i => Y (f i) (g i)), Fintype.prod_sum_type, mul_mul_mul_comm]
  rfl

theorem sourceTop_change (e : (K ⊕ Paired P) ≃ I) (A Y : CBlock I) (B : Matrix K I ℂ) :
    sourceTop e (Yᵀ * A * Y) (B * Y) = sourceTop e A B * Y.det := by
  rw [sourceTop, sourceWord_pull, berezinTop_pull, sourceTop, div_mul_eq_mul_div]

omit [DecidableEq K] [DecidableEq P] in
theorem sourceTop_continuous {X : Type*} [TopologicalSpace X]
    (e : (K ⊕ Paired P) ≃ I) {A : X → CBlock I} {B : X → Matrix K I ℂ}
    (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => sourceTop e (A x) (B x)) := by
  apply Continuous.div_const
  refine berezinTop_continuous (fun x => sourceWord e (A x) (B x)) ?_
  intro g
  apply Continuous.mul
  · apply continuous_finset_prod
    intro k _
    exact (continuous_apply _).comp ((continuous_apply _).comp hb)
  · apply continuous_finset_prod
    intro p _
    exact (continuous_apply _).comp ((continuous_apply _).comp ha)

end XuGap

#print axioms XuGap.linearWord_pull
#print axioms XuGap.sourceWord_pull
#print axioms XuGap.sourceTop_change
#print axioms XuGap.sourceTop_continuous
