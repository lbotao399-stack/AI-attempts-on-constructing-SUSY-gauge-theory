import ActualNativeStructuralZeroMask432
import ActualNativeJetBudgetTriple432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

/-- Complete color-block subtraction on precisely the same original
occurrence, not a disjoint label sum. -/
def actualNativeCommonLabelSubField432(A:ActualCountableColorPath I J Read)(f g:ActualNativePathField432 A X):
    ActualNativePathField432 A X:=fun i j p v=>f i j p v-g i j p v

def actualNativeCommonLabelSubEnvelope432(A:ActualCountableColorPath I J Read)(P Q:ActualNativeCommonPathJetEnvelope432 A):
    ActualNativeCommonPathJetEnvelope432 A where
  e0 i j p:=P.e0 i j p+Q.e0 i j p
  e1 i j p:=P.e1 i j p+Q.e1 i j p
  e2 i j p:=P.e2 i j p+Q.e2 i j p
  pos0 i j p c d:=add_nonneg (P.pos0 i j p c d) (Q.pos0 i j p c d)
  pos1 i j p c d:=add_nonneg (P.pos1 i j p c d) (Q.pos1 i j p c d)
  pos2 i j p c d:=add_nonneg (P.pos2 i j p c d) (Q.pos2 i j p c d)

theorem actualNativeCommonLabelSubBound432(A:ActualCountableColorPath I J Read)(f g:ActualNativePathField432 A X)
    (P Q:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(hg:ActualNativeCommonFieldJetBound432 A g Q s):
    ActualNativeCommonFieldJetBound432 A (actualNativeCommonLabelSubField432 A f g)
      (actualNativeCommonLabelSubEnvelope432 A P Q) s:=by
  constructor
  · intro i j p c d
    exact (hf.smooth i j p c d).sub (hg.smooth i j p c d)
  · intro i j p c d x hx
    exact (norm_sub_le _ _).trans (add_le_add (hf.value i j p c d x hx) (hg.value i j p c d x hx))
  · intro i j p c d x hx u hu
    have hl:ContDiff ℝ 2 (fun t:ℝ=>x+t•u):=contDiff_const.add (contDiff_id.smul contDiff_const)
    have hfl:ContDiff ℝ 2 (fun t:ℝ=>f i j p (x+t•u) c d):=(hf.smooth i j p c d).comp hl
    have hgl:ContDiff ℝ 2 (fun t:ℝ=>g i j p (x+t•u) c d):=(hg.smooth i j p c d).comp hl
    change ‖deriv ((fun t:ℝ=>f i j p (x+t•u) c d)-(fun t:ℝ=>g i j p (x+t•u) c d)) 0‖≤_
    rw [deriv_sub (hfl.differentiable (by norm_num) 0) (hgl.differentiable (by norm_num) 0)]
    exact (norm_sub_le _ _).trans (add_le_add (hf.first i j p c d x hx u hu) (hg.first i j p c d x hx u hu))
  · intro i j p c d x hx u hu
    have hl:ContDiff ℝ 2 (fun t:ℝ=>x+t•u):=contDiff_const.add (contDiff_id.smul contDiff_const)
    have hfl:ContDiff ℝ 2 (fun t:ℝ=>f i j p (x+t•u) c d):=(hf.smooth i j p c d).comp hl
    have hgl:ContDiff ℝ 2 (fun t:ℝ=>g i j p (x+t•u) c d):=(hg.smooth i j p c d).comp hl
    change ‖iteratedDeriv 2 ((fun t:ℝ=>f i j p (x+t•u) c d)-(fun t:ℝ=>g i j p (x+t•u) c d)) 0‖≤_
    rw [iteratedDeriv_sub hfl.contDiffAt hgl.contDiffAt]
    exact (norm_sub_le _ _).trans (add_le_add (hf.second i j p c d x hx u hu) (hg.second i j p c d x hx u hu))

theorem actualNativeCommonLabelSubBudget432(A:ActualCountableColorPath I J Read)
    (P Q:ActualNativeCommonPathJetEnvelope432 A)(b c:ActualNativeJetTriple432)
    (hP:ActualNativePathJetBudgetTriple432 A P b)(hQ:ActualNativePathJetBudgetTriple432 A Q c):
    ActualNativePathJetBudgetTriple432 A (actualNativeCommonLabelSubEnvelope432 A P Q) (b.add c):=
  ⟨actualNativePathEnvelopeAddBudget432 A P.e0 Q.e0 _ _ hP.value hQ.value,
    actualNativePathEnvelopeAddBudget432 A P.e1 Q.e1 _ _ hP.first hQ.first,
    actualNativePathEnvelopeAddBudget432 A P.e2 Q.e2 _ _ hP.second hQ.second⟩
#print axioms actualNativeCommonLabelSubBound432
#print axioms actualNativeCommonLabelSubBudget432
end
end Step17Source.Occupied.Marked
