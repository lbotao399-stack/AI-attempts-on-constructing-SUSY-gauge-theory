import WickJets.Rate

/-! Insert one whole row at each currying step, including the empty word. The final cost has the power of the sum of all row rates. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {A B P Q : ℝ}

variable {n : ℕ}

theorem evaluated (T : E → F [×n]→L[ℝ] G) (f : Fin n → E → F)
    (D C : Fin n → ℝ) (ht : priced K x A P T) (hf : ∀ i, priced K x (D i) (C i) (f i)) :
    priced K x (A + ∑ i, D i) (P * ∏ i, C i) (fun w => T w (fun i => f i w)) := by
  induction n generalizing A P with
  | zero =>
    have eq : (fun w => T w (fun i => f i w)) = (continuousMultilinearCurryFin0 ℝ F G) ∘ T := by
      funext w
      rw [Function.comp_apply,continuousMultilinearCurryFin0_apply]
      exact congrArg (T w) (funext fun i => Fin.elim0 i)
    simpa only [eq,Finset.univ_eq_empty,Finset.sum_empty,Finset.prod_empty,add_zero,mul_one]
      using ht.isometry (continuousMultilinearCurryFin0 ℝ F G)
  | succ n ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => F) G
    have step := (ht.isometry L).apply (hf 0)
    have nextStep := ih _ (fun i => f i.succ) (fun i => D i.succ) (fun i => C i.succ)
      step (fun i => hf i.succ)
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ,← add_assoc,← mul_assoc]
    convert! nextStep using 1
    funext w
    simp only [L,Function.comp_apply,continuousMultilinearCurryLeftEquiv_apply]
    exact congrArg (T w) (funext fun i => by cases i using Fin.cases <;> simp)

theorem inserted (T : F [×n]→L[ℝ] G) (f : Fin n → E → F)
    (D C : Fin n → ℝ) (hf : ∀ i, priced K x (D i) (C i) (f i)) :
    priced K x (∑ i, D i) (‖T‖ * ∏ i, C i) (fun w => T (fun i => f i w)) := by
  simpa only [zero_add] using evaluated _ f D C (constant K x T) hf

end
end XuGap.WickJets
#print axioms XuGap.WickJets.evaluated
#print axioms XuGap.WickJets.inserted
