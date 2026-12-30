import XuGap.WardContactIndex
import XuGap.WardContactWick

/-!
# Determinant of the ordered matching polynomial of a singular form
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Measured XuGap.Measured.Window XuGap.WardGram
namespace XuGap.WardContact

variable {n k : ℕ} [NeZero n] (B : Op n)

def doubledOrder (n : ℕ) :
    Slot n ⊕ Slot n ≃ Fin (slotCount n + slotCount n) :=
  (Equiv.sumCongr (slotOrder n) (slotOrder n)).trans finSumFinEquiv

def cov (u v : Test (Slot n)) := u ⬝ᵥ (v ᵥ* B)

omit [NeZero n] in
theorem double_link :
    link (arrange (doubledOrder n) (double B))
      (order (doubledOrder n) ∘ liftFirst) = cov B := by
  funext u v
  rw [link,Function.comp_apply,Function.comp_apply,arrange_pair,double_pair]
  rfl

theorem scalar_square (h : Bᵀ = -B) (f : Fin k → Test (Slot n)) :
    pairs (cov B) (List.ofFn f) ^ 2 =
      (Matrix.of f * B * (Matrix.of f)ᵀ).det := by
  haveI := slot_nonzero n
  let e := doubledOrder n
  let D := arrange e (double B)
  let u := order e ∘ liftFirst
  have hs := hit_square D u ⟨slotCount n, rfl⟩
    (arrange_skew e _ (double_skew B h)) (@arrange_unit _ _ _ e Sum.instDecidableEq _ (double_unit B)) f
  have hq : link D u = cov B := double_link B
  rw [hq] at hs
  refine hs.trans (congrArg Matrix.det ?_)
  ext i j
  rw [gram_entry,Function.comp_apply,Function.comp_apply,pair]
  change link D u (f j) (f i) = _
  rw [hq,cov,Matrix.mul_apply,dotProduct_comm]
  change (f i ᵥ* B) ⬝ᵥ f j = _
  rw [← show (Matrix.of f * B) i = f i ᵥ* B from Matrix.mul_apply_eq_vecMul _ _ _]
  rfl

#print axioms XuGap.WardContact.doubledOrder
#print axioms XuGap.WardContact.cov
#print axioms XuGap.WardContact.double_link
#print axioms XuGap.WardContact.scalar_square

end XuGap.WardContact
