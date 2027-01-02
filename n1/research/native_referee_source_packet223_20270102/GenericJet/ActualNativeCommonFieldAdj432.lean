import ActualNativeHalfProjectionBudget432
import Mathlib.Analysis.Calculus.Deriv.Star
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

def actualNativePathFieldAdj432(A:ActualCountableColorPath I J Read)(f:ActualNativePathField432 A X):ActualNativePathField432 A.adj X :=
  fun j i p x=>(f i j p x)ᴴ

def actualNativePathCommonJetAdj432(A:ActualCountableColorPath I J Read)(P:ActualNativeCommonPathJetEnvelope432 A):
    ActualNativeCommonPathJetEnvelope432 A.adj where
  e0 j i p c d:=P.e0 i j p d c
  e1 j i p c d:=P.e1 i j p d c
  e2 j i p c d:=P.e2 i j p d c
  pos0 j i p c d:=P.pos0 i j p d c
  pos1 j i p c d:=P.pos1 i j p d c
  pos2 j i p c d:=P.pos2 i j p d c

namespace ActualNativeCommonFieldJetBound432

theorem adj {A:ActualCountableColorPath I J Read}{f:ActualNativePathField432 A X}
    {P:ActualNativeCommonPathJetEnvelope432 A}{s:Set X}
    (hf:ActualNativeCommonFieldJetBound432 A f P s):
    ActualNativeCommonFieldJetBound432 A.adj (actualNativePathFieldAdj432 A f) (actualNativePathCommonJetAdj432 A P) s:=by
  constructor
  · intro j i p c d
    change ContDiff ℝ 2 (fun x=>star (f i j p x d c))
    exact Complex.conjCLE.contDiff.comp (hf.smooth i j p d c)
  · intro j i p c d x hx
    change ‖star (f i j p x d c)‖≤P.e0 i j p d c
    simpa only [norm_star] using hf.value i j p d c x hx
  · intro j i p c d x hx u hu
    change ‖deriv (fun t:ℝ=>star (f i j p (x+t•u) d c)) 0‖≤P.e1 i j p d c
    rw [deriv.star,norm_star]
    exact hf.first i j p d c x hx u hu
  · intro j i p c d x hx u hu
    change ‖iteratedDeriv 2 (fun t:ℝ=>star (f i j p (x+t•u) d c)) 0‖≤P.e2 i j p d c
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,deriv.star',deriv.star,norm_star]
    have h:=hf.second i j p d c x hx u hu
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at h
    exact h
end ActualNativeCommonFieldJetBound432

theorem actualNativePathEnvelopeAdjBudget432(A:ActualCountableColorPath I J Read)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)(b:ℝ≥0∞)
    (hb:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A f) b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A.adj (fun j i p c d=>f i j p d c)) b:=by
  have h(i:I×Fin 3)(j:J×Fin 3):
    actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A.adj (fun j i p c d=>f i j p d c)) j i=
      actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A f) i j:=rfl
  constructor
  · intro j
    unfold actualOldNativeColorPathRowPrice432
    simp_rw [h]
    exact hb.2 j
  · intro i
    unfold actualOldNativeColorPathColPrice432
    simp_rw [h]
    exact hb.1 i

theorem actualNativePathFieldAtAdj432(A:ActualCountableColorPath I J Read)
    (f:ActualNativePathField432 A X)(x:X):
    actualNativePathFieldAt432 A.adj (actualNativePathFieldAdj432 A f) x=(actualNativePathFieldAt432 A f x).adj:=rfl

#print axioms ActualNativeCommonFieldJetBound432.adj
#print axioms actualNativePathEnvelopeAdjBudget432
#print axioms actualNativePathFieldAtAdj432
end
end Step17Source.Occupied.Marked
