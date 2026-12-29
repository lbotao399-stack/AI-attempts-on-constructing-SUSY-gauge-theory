import XuGap.ActualStationaryCountableMarkedRow948

/-! Countable literal coefficient read under product: Fubini uses
absolute summability, preserving every distinct ordered intermediate
and mark label. At degree ≤2 the exact degree split is retained. -/
noncomputable section
namespace XuGap.ActualStationaryCountableMarkedEval948
open scoped BigOperators
open XuGap.ActualStationaryCountableMarkedProduct948
variable {X L R:Type*}

def eval (u:X→ℂ) (c:ℂ) (p:List X):ℂ := c*(p.map u).prod

theorem eval_product (u:X→ℂ) (a b:ℂ) (e f:List X) :
    eval u (a*b) (e++f)=eval u a e*eval u b f := by
  simp only [eval,List.map_append,List.prod_append]
  ring

theorem actual_product_eval (u:X→ℂ) (A:L→ℂ) (B:R→ℂ) (e:L→List X) (f:R→List X)
    (hA:Summable (fun l=>‖eval u (A l) (e l)‖)) (hB:Summable (fun r=>‖eval u (B r) (f r)‖)) :
    Summable (fun t:L×R=>‖eval u (A t.1*B t.2) (e t.1++f t.2)‖) ∧
    (∑' t:L×R,eval u (A t.1*B t.2) (e t.1++f t.2))=
      (∑' l,eval u (A l) (e l))*(∑' r,eval u (B r) (f r)) := by
  obtain ⟨h,_⟩ := positive_product_sum (fun l=>‖eval u (A l) (e l)‖)
    (fun r=>‖eval u (B r) (f r)‖) (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) hA hB
  simp_rw [eval_product,norm_mul]
  refine ⟨h,?_⟩
  exact (hA.of_norm.tsum_mul_tsum hB.of_norm (by
    apply Summable.of_norm
    simpa only [norm_mul] using h)).symm

end XuGap.ActualStationaryCountableMarkedEval948
end
#print axioms XuGap.ActualStationaryCountableMarkedEval948.eval_product
#print axioms XuGap.ActualStationaryCountableMarkedEval948.actual_product_eval
