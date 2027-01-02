import ActualNativePathFieldEvaluation432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {I Read X:Type}[DecidableEq I][NormedAddCommGroup X][NormedSpace ℝ X]

/-- The complete original signed projection path shape. The identity
summand, literal transport, and all binomial occurrences remain distinct. -/
def actualNativeHalfProjectionPath432(A E:ActualCountableColorPath I I Read):ActualCountableColorPath I I Read:=
  (ActualCountableColorPath.one.add (A.mul (ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 E.pow))).scale (1/2:ℂ)

def actualNativeHalfProjectionField432(A E:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 E X):
    ActualNativePathField432 (actualNativeHalfProjectionPath432 A E) X:=
  let V:=ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 E.pow
  let F:=actualNativePathFieldSeries432 E.pow actualOldNativeBandBinomialCoefficient432 (actualNativePathFieldPow432 E g)
  actualNativePathFieldScale432 _ (actualNativePathFieldAdd432 ActualCountableColorPath.one (A.mul V)
    (actualNativePathFieldPow432 E g 0) (actualNativePathFieldMul432 A V f F)) (1/2:ℂ)

theorem actualNativeHalfProjectionFieldAt432(A E:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 E X)(x:X):
    actualNativePathFieldAt432 (actualNativeHalfProjectionPath432 A E) (actualNativeHalfProjectionField432 A E f g) x=
      actualNativeHalfProjectionPath432 (actualNativePathFieldAt432 A f x) (actualNativePathFieldAt432 E g x):=by
  unfold actualNativeHalfProjectionField432 actualNativeHalfProjectionPath432
  dsimp only
  rw [actualNativePathFieldAtScale432,actualNativePathFieldAtAdd432,actualNativePathFieldAtMul432,actualNativePathFieldAtSeries432]
  have hid:actualNativePathFieldAt432 (ActualCountableColorPath.one : ActualCountableColorPath I I Read)
      (actualNativePathFieldPow432 E g 0) x=ActualCountableColorPath.one:=rfl
  have hp:(fun k=>actualNativePathFieldAt432 (E.pow k) (actualNativePathFieldPow432 E g k) x)=
      (actualNativePathFieldAt432 E g x).pow:=funext (actualNativePathFieldAtPow432 E g x)
  rw [hid,hp]

def actualNativeHalfProjectionEnvelope432(A E:ActualCountableColorPath I I Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 E):
    ActualNativeCommonPathJetEnvelope432 (actualNativeHalfProjectionPath432 A E):=
  let V:=ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 E.pow
  let D:=actualNativePathSeriesCommonEnvelope432 E.pow actualOldNativeBandBinomialCoefficient432 (actualNativePathPowCommonJetEnvelope432 E Q)
  actualNativePathCommonJetScale432 _ (actualNativePathCommonJetAdd432 ActualCountableColorPath.one (A.mul V)
    actualNativePathOneEnvelope432 (actualNativePathCommonJetMul432 A V P D)) (1/2:ℂ)

theorem actualNativeHalfProjectionFieldBound432(A E:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 E X)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 E)(s:Set X)
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(hg:ActualNativeCommonFieldJetBound432 E g Q s):
    ActualNativeCommonFieldJetBound432 (actualNativeHalfProjectionPath432 A E) (actualNativeHalfProjectionField432 A E f g)
      (actualNativeHalfProjectionEnvelope432 A E P Q) s:=by
  let hS:=ActualNativeCommonFieldJetBound432.series E.pow actualOldNativeBandBinomialCoefficient432
    (actualNativePathFieldPow432 E g) (actualNativePathPowCommonJetEnvelope432 E Q) s hg.pow
  exact ((hg.pow 0).add (hf.mul hS)).scale (1/2:ℂ)

theorem actualNativeHalfProjectionWeight432(A E:ActualCountableColorPath I I Read)
    (hA:∀i j p,1≤A.weight i j p)(hE:∀i j p,1≤E.weight i j p):
    ∀i j p,1≤(actualNativeHalfProjectionPath432 A E).weight i j p:=by
  intro i j p
  change 1≤(Sum.elim (fun _ : Unit=>1) (fun q : (A.mul (ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 E.pow)).Path i j=>
    A.weight i q.1 q.2.1 * (E.pow q.2.2.1).weight q.1 j q.2.2.2) p)
  cases p with
  | inl p=>change (1:ℝ)≤1; exact le_rfl
  | inr p=>exact one_le_mul_of_one_le_of_one_le (hA i p.1 p.2.1) (actualNativePathWeightPowOne432 E hE p.2.2.1 p.1 j p.2.2.2)

#print axioms actualNativeHalfProjectionFieldAt432
#print axioms actualNativeHalfProjectionFieldBound432
#print axioms actualNativeHalfProjectionWeight432
end
end Step17Source.Occupied.Marked
