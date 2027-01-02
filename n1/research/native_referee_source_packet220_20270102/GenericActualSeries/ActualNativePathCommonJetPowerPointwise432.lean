import ActualNativePathCommonJetPower432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {I Read:Type}[DecidableEq I]
def actualNativePathLinePow432(A:ActualCountableColorPath I I Read)(f:ActualNativePathLine432 A):
    ∀k:ℕ,ActualNativePathLine432 (A.pow k)
  | 0 => fun i j _ _=>if i=j then 1 else 0
  | k+1 => actualNativePathLineMul432 A (A.pow k) f (actualNativePathLinePow432 A f k)

theorem actualNativePathLinePowC2_432(A:ActualCountableColorPath I I Read)(f:ActualNativePathLine432 A)
    (hf:actualNativePathLineC2_432 A f):
    ∀k,actualNativePathLineC2_432 (A.pow k) (actualNativePathLinePow432 A f k):=by
  intro k
  induction k with
  | zero =>
    intro i j p c d
    exact contDiff_const
  | succ k ih =>
    exact actualNativePathLineMulC2_432 A (A.pow k) f (actualNativePathLinePow432 A f k) hf ih

theorem actualNativePathCommonJetPowPointwise432(A:ActualCountableColorPath I I Read)(f:ActualNativePathLine432 A)
    (hf:actualNativePathLineC2_432 A f)(E:ActualNativeCommonPathJetEnvelope432 A)(t:ℝ)
    (h0:∀i j p c d,‖f i j p t c d‖≤E.e0 i j p c d)
    (h1:∀i j p c d,‖(actualNativePathLineD1_432 A f t).coeff i j p c d‖≤E.e1 i j p c d)
    (h2:∀i j p c d,‖(actualNativePathLineD2_432 A f t).coeff i j p c d‖≤E.e2 i j p c d):
    ∀k i j (p:(A.pow k).Path i j) c d,
    let C:=actualNativePathPowCommonJetEnvelope432 A E k
    let V:=actualNativePathLinePow432 A f k
    ‖V i j p t c d‖≤C.e0 i j p c d ∧
    ‖(actualNativePathLineD1_432 (A.pow k) V t).coeff i j p c d‖≤C.e1 i j p c d ∧
    ‖(actualNativePathLineD2_432 (A.pow k) V t).coeff i j p c d‖≤C.e2 i j p c d:=by
  intro k
  induction k with
  | zero =>
    intro i j p c d
    dsimp only [actualNativePathLinePow432,actualNativePathPowCommonJetEnvelope432,
      actualNativePathOneEnvelope432,actualNativePathLineD1_432,actualNativePathLineD2_432,
      actualNativePathWithCoeff432,ActualCountableColorPath.pow]
    constructor
    · by_cases hij:i=j <;> by_cases hcd:c=d <;> simp [hij,hcd,Matrix.one_apply]
    · simp [iteratedDeriv_const]
  | succ k ih =>
    intro i j p c d
    dsimp only [ActualCountableColorPath.pow,actualNativePathLinePow432,actualNativePathPowCommonJetEnvelope432]
    exact actualNativePathCommonJetMulPointwise432 A (A.pow k) f (actualNativePathLinePow432 A f k)
      hf (actualNativePathLinePowC2_432 A f hf k)
      E (actualNativePathPowCommonJetEnvelope432 A E k) t h0
      (fun i j p c d=>(ih i j p c d).1) h1
      (fun i j p c d=>(ih i j p c d).2.1) h2
      (fun i j p c d=>(ih i j p c d).2.2) i j p c d

#print axioms actualNativePathLinePowC2_432
#print axioms actualNativePathCommonJetPowPointwise432
end
end Step17Source.Occupied.Marked
