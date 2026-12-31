import OriginalActualSelectedFirstScoreSource432
import OriginalActualHeldBellScore432

/-! Actual fixed-order score cap on the selected physical branch:
derivative list labels are actual log-density jets of the same curve,
not independent Gaussian coordinates. -/
noncomputable section
open Set MeasureTheory
namespace XuGap.OriginalActualSelectedHigherScoreSource432
open OriginalActualHeldBellScore432 OriginalActualHeldScorePrice432
variable {I:Type*} [Fintype I]

def protectedBell (A:Set (I→ℝ)) (F:ℕ→(I→ℝ)→ℂ) (n:ℕ) (z:I→ℝ):ℂ:=by
  classical
  exact if z∈A then evalTerms (fun i=>F i z) (bell n) else 0

omit [Fintype I] in
theorem term_measurable (F:ℕ→(I→ℝ)→ℂ) (l:List ℕ)
    (h:∀ i∈l,Measurable (F i)):
    Measurable (fun z=>evalTerm (fun i=>F i z) l):=by
  induction l with
  | nil=>simp [evalTerm]
  | cons i l ih=>
    change Measurable (fun z=>F i z*evalTerm (fun j=>F j z) l)
    exact (h i List.mem_cons_self).mul (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))

omit [Fintype I] in
theorem terms_measurable (F:ℕ→(I→ℝ)→ℂ) (L:List (List ℕ))
    (h:∀ l∈L,∀ i∈l,Measurable (F i)):
    Measurable (fun z=>evalTerms (fun i=>F i z) L):=by
  induction L with
  | nil=>simp [evalTerms]
  | cons l L ih=>
    change Measurable (fun z=>evalTerm (fun i=>F i z) l+evalTerms (fun i=>F i z) L)
    exact (term_measurable F l (h l List.mem_cons_self)).add
      (ih (fun m hm i hi=>h m (List.mem_cons_of_mem _ hm) i hi))

omit [Fintype I] in
theorem protectedBell_measurable (A:Set (I→ℝ)) (F:ℕ→(I→ℝ)→ℂ) (n:ℕ)
    (hA:MeasurableSet A) (hF:∀ i,0 < i→i≤n→Measurable (F i)):
    Measurable (protectedBell A F n):=by
  classical
  unfold protectedBell
  apply Measurable.ite hA _ measurable_const
  apply terms_measurable
  intro l hl i hi
  exact hF i ((bell_orders n l hl).2 i hi) ((order_le_sum l i hi).trans_eq (bell_orders n l hl).1)

theorem protectedBell_price (A:Set (I→ℝ)) (F:ℕ→(I→ℝ)→ℂ) (n:ℕ)
    (B:ℝ) (hB:1≤B)
    (h:∀ z∈A,∀ i,0 < i→i≤n→‖F i z‖≤B*(1+energy z)) (z:I→ℝ):
    ‖protectedBell A F n z‖≤((bell n).length:ℝ)*B^n*(1+energy z)^n:=by
  classical
  have hE:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  by_cases hz:z∈A
  · rw [protectedBell,if_pos hz]
    have h1:1≤B*(1+energy z):=by nlinarith
    have hh:=actual_bell_norm (fun i=>F i z) n (B*(1+energy z)) h1 (h z hz)
    simpa [mul_pow,mul_assoc] using hh
  · rw [protectedBell,if_neg hz,norm_zero]
    positivity

theorem actual_higher_score_supplier (A:Set (I→ℝ)) (F:ℕ→(I→ℝ)→ℂ) (n:ℕ)
    (B:ℝ) (hB:1≤B) (hA:MeasurableSet A)
    (hF:∀ i,0 < i→i≤n→Measurable (F i))
    (h:∀ z∈A,∀ i,0 < i→i≤n→‖F i z‖≤B*(1+energy z)):
    let P:=fun z=>‖protectedBell A F n z‖
    let S:=((bell n).length:ℝ)*B^n
    0≤S ∧ Measurable P ∧ (∀ z,‖protectedBell A F n z‖≤P z) ∧
      ∀ z,0≤P z ∧ P z≤S*(1+∑ i,(z i)^2)^n:=by
  dsimp only
  refine ⟨by positivity,(protectedBell_measurable A F n hA hF).norm,
    fun z=>le_rfl,fun z=>⟨norm_nonneg _,?_⟩⟩
  simpa [energy] using protectedBell_price A F n B hB h z

end XuGap.OriginalActualSelectedHigherScoreSource432
#print axioms XuGap.OriginalActualSelectedHigherScoreSource432.term_measurable
#print axioms XuGap.OriginalActualSelectedHigherScoreSource432.terms_measurable
#print axioms XuGap.OriginalActualSelectedHigherScoreSource432.protectedBell_measurable
#print axioms XuGap.OriginalActualSelectedHigherScoreSource432.protectedBell_price
#print axioms XuGap.OriginalActualSelectedHigherScoreSource432.actual_higher_score_supplier
