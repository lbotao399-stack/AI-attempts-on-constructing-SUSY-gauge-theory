import ActualNativeTruncatedSeriesBudget432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {I Read:Type}[DecidableEq I]

/-- Dependent envelope for a literal conditional path bank. Matching
on the same decidable value reduces both dependent path domains. -/
def actualNativePathIfEnvelope432 (p:Prop)[dp:Decidable p]
    (A B:ActualCountableColorPath I I Read)(P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 B):
    ActualNativeCommonPathJetEnvelope432 (if p then A else B):=match dp with
  | .isTrue hp=>P
  | .isFalse hp=>Q

theorem actualNativePathIfEnvelopeBudget432 (p:Prop)[dp:Decidable p]
    (A B:ActualCountableColorPath I I Read)(P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 B)
    (a0 a1 a2 b0 b1 b2:ℝ≥0∞)
    (ha0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) a0)
    (ha1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) a1)
    (ha2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e2) a2)
    (hb0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B Q.e0) b0)
    (hb1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B Q.e1) b1)
    (hb2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B Q.e2) b2):
    let C:=actualNativePathIfEnvelope432 p A B P Q
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (if p then A else B) C.e0) (if p then a0 else b0) ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (if p then A else B) C.e1) (if p then a1 else b1) ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (if p then A else B) C.e2) (if p then a2 else b2):=by
  cases dp with
  | isTrue h=>exact ⟨ha0,ha1,ha2⟩
  | isFalse h=>exact ⟨hb0,hb1,hb2⟩

def actualNativeBareGroupedTerm432(D T:ActualCountableColorPath I I Read)(k j r:ℕ):ActualCountableColorPath I I Read:=
  if r<k then (D.pow j).mul (T.pow r) else ActualCountableColorPath.zero

def actualNativeBareGroupedTermEnvelope432(D T:ActualCountableColorPath I I Read)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)(k j r:ℕ):
    ActualNativeCommonPathJetEnvelope432 (actualNativeBareGroupedTerm432 D T k j r):=
  actualNativePathIfEnvelope432 (r<k) ((D.pow j).mul (T.pow r)) ActualCountableColorPath.zero
    (actualNativePathCommonJetMul432 (D.pow j) (T.pow r) (actualNativePathPowCommonJetEnvelope432 D P j) (actualNativePathPowCommonJetEnvelope432 T Q r)) actualNativePathZeroCommonEnvelope432

def actualNativeBareGroupedInner432(D T:ActualCountableColorPath I I Read)(k j:ℕ):ActualCountableColorPath I I Read:=
  ActualCountableColorPath.series (fun r=>(signCoeff (j*k+r):ℂ)) (actualNativeBareGroupedTerm432 D T k j)

def actualNativeBareGroupedInnerEnvelope432(D T:ActualCountableColorPath I I Read)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)(k j:ℕ):
    ActualNativeCommonPathJetEnvelope432 (actualNativeBareGroupedInner432 D T k j):=
  actualNativePathSeriesCommonEnvelope432 (actualNativeBareGroupedTerm432 D T k j) (fun r=>(signCoeff (j*k+r):ℂ))
    (actualNativeBareGroupedTermEnvelope432 D T P Q k j)

def actualNativeBareGroupedSign432(D T:ActualCountableColorPath I I Read)(k:ℕ):ActualCountableColorPath I I Read:=
  ActualCountableColorPath.series (fun _=>1) (actualNativeBareGroupedInner432 D T k)

def actualNativeBareGroupedSignEnvelope432(D T:ActualCountableColorPath I I Read)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)(k:ℕ):
    ActualNativeCommonPathJetEnvelope432 (actualNativeBareGroupedSign432 D T k):=
  actualNativePathSeriesCommonEnvelope432 (actualNativeBareGroupedInner432 D T k) (fun _=>1)
    (actualNativeBareGroupedInnerEnvelope432 D T P Q k)

/-- Exact finite remainder majorants. The exponentially summable block
index j uses the original quarter D bank; r is the original finite
remainder label inside each block. -/
def actualNativeBareRemainderJetBudget432(b c q0 q1 q2:ℝ≥0∞)(r:ℕ):ℝ≥0∞×ℝ≥0∞×ℝ≥0∞:=
  let t:=actualNativePathJetRecurrence432 q0 q1 q2 r
  (t.1,4*b*t.1+t.2.1,(4*c+32*b^2)*t.1+2*(4*b*t.2.1)+t.2.2)

theorem actualNativeBareGroupedTermBudget432(D T:ActualCountableColorPath I I Read)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)
    (b c q0 q1 q2:ℝ≥0∞)(k j r:ℕ)
    (hd0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 D P.e0) (1/4))
    (hd1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 D P.e1) b)
    (hd2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 D P.e2) c)
    (ht0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 T Q.e0) q0)
    (ht1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 T Q.e1) q1)
    (ht2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 T Q.e2) q2):
    let A:=actualNativeBareGroupedTerm432 D T k j r
    let C:=actualNativeBareGroupedTermEnvelope432 D T P Q k j r
    let B:=actualNativeBareRemainderJetBudget432 b c q0 q1 q2 r
    let w:ℝ≥0∞:=(1/2)^j
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A C.e0) (if r<k then w*B.1 else 0) ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A C.e1) (if r<k then w*B.2.1 else 0) ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A C.e2) (if r<k then w*B.2.2 else 0):=by
  let w:ℝ≥0∞:=(1/2)^j
  let t:=actualNativePathJetRecurrence432 q0 q1 q2 r
  let C:=actualNativePathCommonJetMul432 (D.pow j) (T.pow r) (actualNativePathPowCommonJetEnvelope432 D P j) (actualNativePathPowCommonJetEnvelope432 T Q r)
  have hD:=actualNativePathCommonJetPowBudget432 D P (1/4) b c hd0 hd1 hd2 j
  have hT:=actualNativePathCommonJetPowBudget432 T Q q0 q1 q2 ht0 ht1 ht2 r
  have hRec:=actualNativeQuarterPathJetRecurrence432 b c j
  have hd0':ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (D.pow j) (actualNativePathPowCommonJetEnvelope432 D P j).e0) w:=
    actualNativePathBudgetMono432 _ _ _ hD.1 (by simpa [w] using hRec.1)
  have hd1':ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (D.pow j) (actualNativePathPowCommonJetEnvelope432 D P j).e1) (4*b*w):=
    actualNativePathBudgetMono432 _ _ _ hD.2.1 hRec.2.1
  have hd2':ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (D.pow j) (actualNativePathPowCommonJetEnvelope432 D P j).e2) ((4*c+32*b^2)*w):=
    actualNativePathBudgetMono432 _ _ _ hD.2.2 hRec.2.2
  have hM:=actualNativePathCommonJetMulBudget432 (D.pow j) (T.pow r)
    (actualNativePathPowCommonJetEnvelope432 D P j) (actualNativePathPowCommonJetEnvelope432 T Q r)
    w t.1 (4*b*w) t.2.1 ((4*c+32*b^2)*w) t.2.2 hd0' hT.1 hd1' hT.2.1 hd2' hT.2.2
  have hm1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 ((D.pow j).mul (T.pow r)) C.e1) (w*(4*b*t.1+t.2.1)):=by
    convert hM.2.1 using 1 <;> ring
  have hm2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 ((D.pow j).mul (T.pow r)) C.e2) (w*((4*c+32*b^2)*t.1+2*(4*b*t.2.1)+t.2.2)):=by
    convert hM.2.2 using 1 <;> ring
  exact actualNativePathIfEnvelopeBudget432 (r<k) ((D.pow j).mul (T.pow r)) ActualCountableColorPath.zero C actualNativePathZeroCommonEnvelope432
    _ _ _ 0 0 0 hM.1 hm1 hm2 (actualNativePathZeroAnyEnvelopeBudget432 _) (actualNativePathZeroAnyEnvelopeBudget432 _) (actualNativePathZeroAnyEnvelopeBudget432 _)

theorem actualNativeBareGroupedSignBudget432(D T:ActualCountableColorPath I I Read)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)
    (b c q0 q1 q2:ℝ≥0∞)(k:ℕ)
    (hd0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 D P.e0) (1/4))
    (hd1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 D P.e1) b)
    (hd2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 D P.e2) c)
    (ht0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 T Q.e0) q0)
    (ht1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 T Q.e1) q1)
    (ht2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 T Q.e2) q2):
    let A:=actualNativeBareGroupedSign432 D T k
    let C:=actualNativeBareGroupedSignEnvelope432 D T P Q k
    let B:=actualNativeBareRemainderJetBudget432 b c q0 q1 q2
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A C.e0) (2*∑r∈Finset.range k,(B r).1) ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A C.e1) (2*∑r∈Finset.range k,(B r).2.1) ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A C.e2) (2*∑r∈Finset.range k,(B r).2.2):=by
  let B:=actualNativeBareRemainderJetBudget432 b c q0 q1 q2
  let A:=actualNativeBareGroupedInner432 D T k
  let C:=actualNativeBareGroupedInnerEnvelope432 D T P Q k
  have h(j r:ℕ):=actualNativeBareGroupedTermBudget432 D T P Q b c q0 q1 q2 k j r hd0 hd1 hd2 ht0 ht1 ht2
  have hi0(j:ℕ):ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A j) (C j).e0) ((∑r∈Finset.range k,(B r).1)*(1/2:ℝ≥0∞)^j):=by
    have h0:=actualNativeTruncatedSeriesBudget432 (actualNativeBareGroupedTerm432 D T k j) (fun r=>(signCoeff (j*k+r):ℂ))
      (fun r=>(actualNativeBareGroupedTermEnvelope432 D T P Q k j r).e0) k (fun r=>(1/2:ℝ≥0∞)^j*(B r).1)
      (fun r=>actualOldNativeBareSignCoeffNorm432 (j*k+r)) (fun r=>(h j r).1)
    rw [←Finset.mul_sum,mul_comm ((1/2:ℝ≥0∞)^j) (∑r∈Finset.range k,(B r).1)] at h0
    exact h0
  have hi1(j:ℕ):ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A j) (C j).e1) ((∑r∈Finset.range k,(B r).2.1)*(1/2:ℝ≥0∞)^j):=by
    have h1:=actualNativeTruncatedSeriesBudget432 (actualNativeBareGroupedTerm432 D T k j) (fun r=>(signCoeff (j*k+r):ℂ))
      (fun r=>(actualNativeBareGroupedTermEnvelope432 D T P Q k j r).e1) k (fun r=>(1/2:ℝ≥0∞)^j*(B r).2.1)
      (fun r=>actualOldNativeBareSignCoeffNorm432 (j*k+r)) (fun r=>(h j r).2.1)
    rw [←Finset.mul_sum,mul_comm ((1/2:ℝ≥0∞)^j) (∑r∈Finset.range k,(B r).2.1)] at h1
    exact h1
  have hi2(j:ℕ):ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A j) (C j).e2) ((∑r∈Finset.range k,(B r).2.2)*(1/2:ℝ≥0∞)^j):=by
    have h2:=actualNativeTruncatedSeriesBudget432 (actualNativeBareGroupedTerm432 D T k j) (fun r=>(signCoeff (j*k+r):ℂ))
      (fun r=>(actualNativeBareGroupedTermEnvelope432 D T P Q k j r).e2) k (fun r=>(1/2:ℝ≥0∞)^j*(B r).2.2)
      (fun r=>actualOldNativeBareSignCoeffNorm432 (j*k+r)) (fun r=>(h j r).2.2)
    rw [←Finset.mul_sum,mul_comm ((1/2:ℝ≥0∞)^j) (∑r∈Finset.range k,(B r).2.2)] at h2
    exact h2
  exact ⟨actualNativePathSeriesCommonBudget432 A (fun _=>1) (fun j=>(C j).e0) _ (by simp) hi0,
    actualNativePathSeriesCommonBudget432 A (fun _=>1) (fun j=>(C j).e1) _ (by simp) hi1,
    actualNativePathSeriesCommonBudget432 A (fun _=>1) (fun j=>(C j).e2) _ (by simp) hi2⟩
#print axioms actualNativeBareGroupedTermBudget432
#print axioms actualNativeBareGroupedSignBudget432
end
end Step17Source.Occupied.Marked
