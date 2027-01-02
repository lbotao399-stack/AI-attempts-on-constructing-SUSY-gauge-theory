import ActualNativeBareGroupedSignField432
import ActualNativePhysicalAFAGField432
import ActualNativeCommonPathEvaluatedDerivativeBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {I Read X:Type}[DecidableEq I][NormedAddCommGroup X][NormedSpace ℝ X]

def actualNativeBareProjectionPath432(H D T:ActualCountableColorPath I I Read)(k:ℕ):ActualCountableColorPath I I Read:=
  (ActualCountableColorPath.one.add ((H.mul (actualNativeBareGroupedSign432 D T k)).scale (1/16:ℂ))).scale (1/2:ℂ)

def actualNativeBareProjectionField432(H D T:ActualCountableColorPath I I Read)
    (h:ActualNativePathField432 H X)(d:ActualNativePathField432 D X)(t:ActualNativePathField432 T X)(k:ℕ):
    ActualNativePathField432 (actualNativeBareProjectionPath432 H D T k) X:=
  actualNativePathFieldScale432 _ (actualNativePathFieldAdd432 _ _ actualNativeIdentityPathField432
    (actualNativePathFieldScale432 _ (actualNativePathFieldMul432 _ _ h (actualNativeBareGroupedSignField432 D T d t k)) (1/16:ℂ))) (1/2:ℂ)

def actualNativeBareProjectionEnvelope432(H D T:ActualCountableColorPath I I Read)
    (P:ActualNativeCommonPathJetEnvelope432 H)(Q:ActualNativeCommonPathJetEnvelope432 D)(R:ActualNativeCommonPathJetEnvelope432 T)(k:ℕ):
    ActualNativeCommonPathJetEnvelope432 (actualNativeBareProjectionPath432 H D T k):=
  actualNativePathCommonJetScale432 _ (actualNativePathCommonJetAdd432 _ _ actualNativePathOneEnvelope432
    (actualNativePathCommonJetScale432 _ (actualNativePathCommonJetMul432 _ _ P (actualNativeBareGroupedSignEnvelope432 D T Q R k)) (1/16:ℂ))) (1/2:ℂ)

theorem actualNativeBareProjectionFieldBound432(H D T:ActualCountableColorPath I I Read)
    (h:ActualNativePathField432 H X)(d:ActualNativePathField432 D X)(t:ActualNativePathField432 T X)
    (P:ActualNativeCommonPathJetEnvelope432 H)(Q:ActualNativeCommonPathJetEnvelope432 D)(R:ActualNativeCommonPathJetEnvelope432 T)(s:Set X)(k:ℕ)
    (hH:ActualNativeCommonFieldJetBound432 H h P s)(hD:ActualNativeCommonFieldJetBound432 D d Q s)(hT:ActualNativeCommonFieldJetBound432 T t R s):
    ActualNativeCommonFieldJetBound432 (actualNativeBareProjectionPath432 H D T k) (actualNativeBareProjectionField432 H D T h d t k)
      (actualNativeBareProjectionEnvelope432 H D T P Q R k) s:=
  ((actualNativeIdentityPathFieldBound432 s).add ((hH.mul (actualNativeBareGroupedSignFieldBound432 D T d t Q R s hD hT k)).scale (1/16:ℂ))).scale (1/2:ℂ)

theorem actualNativeBareProjectionFieldAt432(H D T:ActualCountableColorPath I I Read)
    (h:ActualNativePathField432 H X)(d:ActualNativePathField432 D X)(t:ActualNativePathField432 T X)(k:ℕ)(x:X):
    actualNativePathFieldAt432 (actualNativeBareProjectionPath432 H D T k) (actualNativeBareProjectionField432 H D T h d t k) x=
      actualNativeBareProjectionPath432 (actualNativePathFieldAt432 H h x) (actualNativePathFieldAt432 D d x) (actualNativePathFieldAt432 T t x) k:=by
  unfold actualNativeBareProjectionField432 actualNativeBareProjectionPath432
  rw [actualNativePathFieldAtScale432,actualNativePathFieldAtAdd432,actualNativeIdentityPathFieldAt432,actualNativePathFieldAtScale432,actualNativePathFieldAtMul432,actualNativeBareGroupedSignFieldAt432]

/-- No invented or discarded remainder labels: this is the exact
original H/16 times grouped sign series with the half identity. -/
def actualNativeBareProjectionJetBudgetValues432(h0 h1 h2 d1 d2 t0 t1 t2:ℝ≥0∞)(k:ℕ):ℝ≥0∞×ℝ≥0∞×ℝ≥0∞:=
  let B:=actualNativeBareRemainderJetBudget432 d1 d2 t0 t1 t2
  let q0:=2*∑r∈Finset.range k,(B r).1
  let q1:=2*∑r∈Finset.range k,(B r).2.1
  let q2:=2*∑r∈Finset.range k,(B r).2.2
  let a:=ENNReal.ofReal ‖(1/16:ℂ)‖
  let b:=ENNReal.ofReal ‖(1/2:ℂ)‖
  (b*(1+a*(h0*q0)),b*(0+a*(h1*q0+h0*q1)),b*(0+a*(h2*q0+2*(h1*q1)+h0*q2)))

theorem actualNativeBareProjectionBudget432(H D T:ActualCountableColorPath I I Read)
    (P:ActualNativeCommonPathJetEnvelope432 H)(Q:ActualNativeCommonPathJetEnvelope432 D)(R:ActualNativeCommonPathJetEnvelope432 T)
    (h0 h1 h2 d1 d2 t0 t1 t2:ℝ≥0∞)(k:ℕ)
    (hH0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H P.e0) h0)
    (hH1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H P.e1) h1)
    (hH2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H P.e2) h2)
    (hD0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 D Q.e0) (1/4))
    (hD1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 D Q.e1) d1)
    (hD2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 D Q.e2) d2)
    (hT0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 T R.e0) t0)
    (hT1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 T R.e1) t1)
    (hT2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 T R.e2) t2):
    let A:=actualNativeBareProjectionPath432 H D T k
    let C:=actualNativeBareProjectionEnvelope432 H D T P Q R k
    let V:=actualNativeBareProjectionJetBudgetValues432 h0 h1 h2 d1 d2 t0 t1 t2 k
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A C.e0) V.1 ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A C.e1) V.2.1 ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A C.e2) V.2.2:=by
  let B:=actualNativeBareRemainderJetBudget432 d1 d2 t0 t1 t2
  let E:=actualNativeBareGroupedSign432 D T k
  let J:=actualNativeBareGroupedSignEnvelope432 D T Q R k
  let q0:=2*∑r∈Finset.range k,(B r).1
  let q1:=2*∑r∈Finset.range k,(B r).2.1
  let q2:=2*∑r∈Finset.range k,(B r).2.2
  let a:=ENNReal.ofReal ‖(1/16:ℂ)‖
  let C:=actualNativePathCommonJetMul432 H E P J
  let I0:ActualCountableColorPath I I Read:=ActualCountableColorPath.one
  let I1:ActualNativeCommonPathJetEnvelope432 I0:=actualNativePathOneEnvelope432
  let S:=actualNativePathCommonJetScale432 (H.mul E) C (1/16:ℂ)
  have hE:=actualNativeBareGroupedSignBudget432 D T Q R d1 d2 t0 t1 t2 k hD0 hD1 hD2 hT0 hT1 hT2
  have hM:=actualNativePathCommonJetMulBudget432 H E P J h0 q0 h1 q1 h2 q2 hH0 hE.1 hH1 hE.2.1 hH2 hE.2.2
  have hI:=actualNativeIdentityPathEnvelopeBudget432 (I:=I) (Read:=Read)
  refine ⟨?_,?_,?_⟩
  · exact actualNativePathEnvelopeScaleBudget432 _ _ (1/2:ℂ) _
      (actualNativePathEnvelopeAddDisjointBudget432 I0 ((H.mul E).scale (1/16:ℂ)) I1.e0 S.e0 _ _ hI.1
        (actualNativePathEnvelopeScaleBudget432 (H.mul E) C.e0 (1/16:ℂ) _ hM.1))
  · exact actualNativePathEnvelopeScaleBudget432 _ _ (1/2:ℂ) _
      (actualNativePathEnvelopeAddDisjointBudget432 I0 ((H.mul E).scale (1/16:ℂ)) I1.e1 S.e1 _ _ hI.2.1
        (actualNativePathEnvelopeScaleBudget432 (H.mul E) C.e1 (1/16:ℂ) _ hM.2.1))
  · exact actualNativePathEnvelopeScaleBudget432 _ _ (1/2:ℂ) _
      (actualNativePathEnvelopeAddDisjointBudget432 I0 ((H.mul E).scale (1/16:ℂ)) I1.e2 S.e2 _ _ hI.2.2
        (actualNativePathEnvelopeScaleBudget432 (H.mul E) C.e2 (1/16:ℂ) _ hM.2.2))
#print axioms actualNativeBareProjectionFieldBound432
#print axioms actualNativeBareProjectionFieldAt432
#print axioms actualNativeBareProjectionBudget432
end
end Step17Source.Occupied.Marked
