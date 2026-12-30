import ThermalWords.ProjectSkew

/-! Replace the quadratic kernel one pair at a time, retaining the original normalizing factor and all single sources. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}
open Finset Equiv
variable {r : ℕ}
variable [NeZero N]

def placed (f : Rows N k) (A : Fin r → Kernel N) (x : Fin N → Fin N) :=
  singles f x * ∏ l, A l (x (first N k l)) (x (second N k l))

theorem place_eq (f : Rows N k) (A : Fin r → Kernel N) (j : Fin r) (x : Fin N → Fin N) :
    placed f A x = A j (x (first N k j)) (x (second N k j)) * rest f A j x := by
  unfold placed rest
  rw [← mul_prod_erase _ _ (mem_univ j)]
  ring

theorem replace_pair (f : Rows N k) (A : Fin r → Kernel N) (h : k + 2*r = N) (j : Fin r) :
    alternate (placed f (Function.update A j (skewPart (A j)))) = alternate (placed f A) := by
  let B := Function.update A j (skewPart (A j))
  have e (x) : rest f B j x = rest f A j x := by
    unfold rest
    congr 1
    apply prod_congr rfl
    intro l hl
    rw [show B l = A l from Function.update_of_ne (mem_erase.mp hl).1 _ _]
  apply symmetric_change _ _ (first_second h j j)
  intro x
  simp only [place_eq f _ j,show ∀ x, rest f (Function.update A j (skewPart (A j))) j x =
    rest f A j x from e,rest_fixed f A h,Function.update_self,Function.comp_apply,
    swap_apply_left,swap_apply_right]
  rw [← sub_mul,← sub_mul,symmetric_defect]

theorem replace_all (f : Rows N k) (M : Kernel N) (h : k + 2*r = N) :
    alternate (integrand (skewPart M) r f) = alternate (integrand M r f) := by
  let B (s : Finset (Fin r)) := fun l => if l ∈ s then skewPart M else M
  have t (s : Finset (Fin r)) : alternate (placed f (B s)) = alternate (integrand M r f) := by
    induction s using Finset.induction_on with
    | empty => simp [B]; rfl
    | @insert j s hj ih =>
      have e : B (insert j s) = Function.update (B s) j (skewPart (B s j)) := by
        funext l
        by_cases p : l=j
        · subst l; simp [B,hj]
        · rw [Function.update_of_ne p]
          simp [B,p]
      rw [e,replace_pair f _ h,ih]
  simpa only [B,mem_univ,if_true,placed,integrand,pairs] using t univ

theorem ordered_skewPart (M : Kernel N) (f : Rows N k) :
    orderedWord N k (skewPart M) f = orderedWord N k M f := by
  by_cases h : k ≤ N ∧ (N-k)%2=0
  · have e : k + 2*((N-k)/2) = N := by omega
    rw [ordered_balance _ _ e,ordered_balance _ _ e,replace_all _ _ e]
  · rw [word_empty_degree _ _ h,word_empty_degree _ _ h]

#print axioms ThermalWords.placed
#print axioms ThermalWords.place_eq
#print axioms ThermalWords.replace_pair
#print axioms ThermalWords.replace_all
#print axioms ThermalWords.ordered_skewPart

end ThermalWords
end
