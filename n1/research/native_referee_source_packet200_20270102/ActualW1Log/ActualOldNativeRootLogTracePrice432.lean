import ActualOldNativeRootLogFiniteGroupedPrice432
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {I Read:Type}
theorem actualOldNativeRootTraceFinitePrice432(raw flat:ActualOldNativeRootContourFamily432 I Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi t:ℝ)(i:I)(keep:Finset ((raw.bank 0).Path i i))(B:ℝ)
    (h:∀a:Fin 3,∑p∈keep,(raw.bank 0).weight i i p*
      ‖(raw.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
        ((raw.shape _).shape i i p) a a-
        (flat.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
        ((flat.shape _).shape i i (matchPath i p)) a a‖≤B):
    (∑p∈keep,(raw.bank 0).weight i i p*‖actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t‖)≤3*B:=by
  let ζ:=actualOldNativeCompressionContourPoint432 lo hi t
  let w:=fun p=>(raw.bank 0).weight i i p
  let M:=fun p=>(raw.bank ζ).coeff i i ((raw.shape ζ).shape i i p)-
    (flat.bank ζ).coeff i i ((flat.shape ζ).shape i i (matchPath i p))
  have he(p:(raw.bank 0).Path i i):actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t=∑a:Fin 3,M p a a:=by
    unfold actualOldNativeRootContourTraceDelta432 actualOldNativeRootContourTrace432 Matrix.trace
    simp only [M,Matrix.sub_apply,Finset.sum_sub_distrib]
    rfl
  calc
    (∑p∈keep,w p*‖actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t‖)≤
      ∑p∈keep,w p*(∑a:Fin 3,‖M p a a‖):=by
        apply Finset.sum_le_sum
        intro p hp
        rw [he]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) ((raw.bank 0).weight_nonneg i i p)
    _=∑a:Fin 3,∑p∈keep,w p*‖M p a a‖:=by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _≤∑a:Fin 3,B:=by
      apply Finset.sum_le_sum
      intro a _
      exact h a
    _=3*B:=by simp

theorem actualOldNativeRootLogFiniteCompleteColorPrice432(raw flat:ActualOldNativeRootContourFamily432 I Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi:ℝ)(hlo:0<lo)(hhi:0≤hi)(i:I)(keep:Finset ((raw.bank 0).Path i i))(B:ℝ)(hB:0≤B)
    (hr:∀p∈keep,IntervalIntegrable (actualOldNativeRootContourIntegrand432 raw lo hi i p) volume 0 1)
    (hf:∀p∈keep,IntervalIntegrable (actualOldNativeRootContourIntegrand432 flat lo hi i (matchPath i p)) volume 0 1)
    (h:∀t∈Set.Icc (0:ℝ) 1,∀a:Fin 3,∑p∈keep,(raw.bank 0).weight i i p*
      ‖(raw.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
        ((raw.shape _).shape i i p) a a-
        (flat.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
        ((flat.shape _).shape i i (matchPath i p)) a a‖≤B):
    (∑p∈keep,(raw.bank 0).weight i i p*‖actualOldNativeRootLogPathDifference432 raw flat matchPath lo hi i p‖)≤
      (actualOldNativeContourLogBound432 lo hi*hi/4)*(3*B):=
  actualOldNativeRootLogFiniteGroupedPrice432 raw flat matchPath lo hi hlo hhi i keep (3*B) (by positivity) hr hf
    (fun t ht=>actualOldNativeRootTraceFinitePrice432 raw flat matchPath lo hi t i keep B (h t ht))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootTraceFinitePrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootLogFiniteCompleteColorPrice432
