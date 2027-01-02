import ActualNativePhysicalGramKTReceiver432
import ActualOldNativeCompressionCorrectorPaths432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {I Read X:Type}[DecidableEq I][NormedAddCommGroup X][NormedSpace ℝ X]

def actualNativeNeumannField432(E:ActualCountableColorPath I I Read)(f:ActualNativePathField432 E X):
    ActualNativePathField432 (ActualCountableColorPath.series (fun _=>1) E.pow) X:=
  actualNativePathFieldSeries432 E.pow (fun _=>1) (actualNativePathFieldPow432 E f)
def actualNativeNeumannEnvelope432(E:ActualCountableColorPath I I Read)(P:ActualNativeCommonPathJetEnvelope432 E):
    ActualNativeCommonPathJetEnvelope432 (ActualCountableColorPath.series (fun _=>1) E.pow):=
  actualNativePathSeriesCommonEnvelope432 E.pow (fun _=>1) (actualNativePathPowCommonJetEnvelope432 E P)
def actualNativeNeumannJetBudget432(b c:ℝ≥0∞):ActualNativeJetTriple432:=(2,2*(4*b),2*(4*c+32*b^2))

theorem actualNativeNeumannBound432(E:ActualCountableColorPath I I Read)(f:ActualNativePathField432 E X)
    (P:ActualNativeCommonPathJetEnvelope432 E)(s:Set X)(hf:ActualNativeCommonFieldJetBound432 E f P s):
    ActualNativeCommonFieldJetBound432 (ActualCountableColorPath.series (fun _=>1) E.pow)
      (actualNativeNeumannField432 E f) (actualNativeNeumannEnvelope432 E P) s:=
  ActualNativeCommonFieldJetBound432.series _ _ _ _ s hf.pow

theorem actualNativeNeumannAt432(E:ActualCountableColorPath I I Read)(f:ActualNativePathField432 E X)(x:X):
    actualNativePathFieldAt432 (ActualCountableColorPath.series (fun _=>1) E.pow) (actualNativeNeumannField432 E f) x=
      ActualCountableColorPath.series (fun _=>1) (actualNativePathFieldAt432 E f x).pow:=by
  unfold actualNativeNeumannField432
  rw [actualNativePathFieldAtSeries432]
  congr 1
  funext k
  exact actualNativePathFieldAtPow432 E f x k

/-- Same literal complete countable Neumann series. The common residual
source price must already be at most a quarter. Nothing here supplies
the physical residual smallness. -/
theorem actualNativeNeumannBudget432(E:ActualCountableColorPath I I Read)(P:ActualNativeCommonPathJetEnvelope432 E)
    (b c:ℝ≥0∞)(h:ActualNativePathJetBudgetTriple432 E P (1/4,b,c)):
    ActualNativePathJetBudgetTriple432 (ActualCountableColorPath.series (fun _=>1) E.pow)
      (actualNativeNeumannEnvelope432 E P) (actualNativeNeumannJetBudget432 b c):=by
  have hpow:=actualNativePathCommonJetPowBudget432 E P (1/4) b c h.value h.first h.second
  constructor
  · simpa [actualNativeNeumannEnvelope432,actualNativeNeumannJetBudget432,actualNativePathSeriesCommonEnvelope432] using
      (actualNativePathSeriesCommonBudget432 E.pow (fun _=>1) (fun k=>(actualNativePathPowCommonJetEnvelope432 E P k).e0)
        1 (fun _=>by simp) (fun k=>actualNativePathBudgetMono432 _ _ _ (hpow k).1
          (by simpa using (actualNativeQuarterPathJetRecurrence432 b c k).1)))
  · exact actualNativePathSeriesCommonBudget432 E.pow (fun _=>1) (fun k=>(actualNativePathPowCommonJetEnvelope432 E P k).e1)
        (4*b) (fun _=>by simp) (fun k=>actualNativePathBudgetMono432 _ _ _ (hpow k).2.1 (actualNativeQuarterPathJetRecurrence432 b c k).2.1)
  · exact actualNativePathSeriesCommonBudget432 E.pow (fun _=>1) (fun k=>(actualNativePathPowCommonJetEnvelope432 E P k).e2)
        (4*c+32*b^2) (fun _=>by simp) (fun k=>actualNativePathBudgetMono432 _ _ _ (hpow k).2.2 (actualNativeQuarterPathJetRecurrence432 b c k).2.2)

theorem actualNativeNeumannWeight432(E:ActualCountableColorPath I I Read)(h:ActualNativeWeightOne432 E):
    ActualNativeWeightOne432 (ActualCountableColorPath.series (fun _=>1) E.pow):=by
  intro i j p; exact actualNativePathWeightPowOne432 E h p.1 i j p.2

theorem actualNativeNeumannJetFinite432(b c:ℝ≥0∞)(hb:b≠⊤)(hc:c≠⊤):(actualNativeNeumannJetBudget432 b c).Finite:=by
  dsimp [actualNativeNeumannJetBudget432,ActualNativeJetTriple432.Finite]
  refine ⟨by norm_num,?_,?_⟩ <;> finiteness

variable {n m:ℕ}[NeZero n][NeZero m]
local notation "Comp" => ActualOldNativeSpinCompression432 n m
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

def actualNativeCompressionInverseField432(A E:ActualCountableColorPath Comp Comp Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 E X):
    ActualNativePathField432 (actualOldNativeCompressionCountableInverse432 A E) X:=
  actualNativePathFieldMul432 A _ f (actualNativeNeumannField432 E g)

def actualNativeCompressionInverseEnvelope432(A E:ActualCountableColorPath Comp Comp Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(R:ActualNativeCommonPathJetEnvelope432 E):
    ActualNativeCommonPathJetEnvelope432 (actualOldNativeCompressionCountableInverse432 A E):=
  actualNativePathCommonJetMul432 A _ P (actualNativeNeumannEnvelope432 E R)

theorem actualNativeCompressionInverseFieldBound432(A E:ActualCountableColorPath Comp Comp Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 E X)
    (P:ActualNativeCommonPathJetEnvelope432 A)(R:ActualNativeCommonPathJetEnvelope432 E)(s:Set X)
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(hg:ActualNativeCommonFieldJetBound432 E g R s):
    ActualNativeCommonFieldJetBound432 (actualOldNativeCompressionCountableInverse432 A E)
      (actualNativeCompressionInverseField432 A E f g) (actualNativeCompressionInverseEnvelope432 A E P R) s:=
  hf.mul (actualNativeNeumannBound432 E g R s hg)

theorem actualNativeCompressionInverseFieldAt432(A E:ActualCountableColorPath Comp Comp Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 E X)(x:X):
    actualNativePathFieldAt432 (actualOldNativeCompressionCountableInverse432 A E) (actualNativeCompressionInverseField432 A E f g) x=
      actualOldNativeCompressionCountableInverse432 (actualNativePathFieldAt432 A f x) (actualNativePathFieldAt432 E g x):=by
  unfold actualNativeCompressionInverseField432 actualOldNativeCompressionCountableInverse432
  rw [actualNativePathFieldAtMul432,actualNativeNeumannAt432]

theorem actualNativeCompressionInverseBudget432(A E:ActualCountableColorPath Comp Comp Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(R:ActualNativeCommonPathJetEnvelope432 E)
    (a:ActualNativeJetTriple432)(b c:ℝ≥0∞)(ha:ActualNativePathJetBudgetTriple432 A P a)(he:ActualNativePathJetBudgetTriple432 E R (1/4,b,c)):
    ActualNativePathJetBudgetTriple432 (actualOldNativeCompressionCountableInverse432 A E)
      (actualNativeCompressionInverseEnvelope432 A E P R) (a.mul (actualNativeNeumannJetBudget432 b c)):=
  ha.mul (actualNativeNeumannBudget432 E R b c he)

theorem actualNativeCompressionInverseWeight432(A E:ActualCountableColorPath Comp Comp Read)
    (ha:ActualNativeWeightOne432 A)(he:ActualNativeWeightOne432 E):
    ActualNativeWeightOne432 (actualOldNativeCompressionCountableInverse432 A E):=
  ha.mul (actualNativeNeumannWeight432 E he)
#print axioms actualNativeCompressionInverseFieldBound432
#print axioms actualNativeCompressionInverseFieldAt432
#print axioms actualNativeCompressionInverseBudget432
#print axioms actualNativeCompressionInverseWeight432
#print axioms actualNativeNeumannJetFinite432
end
end Step17Source.Occupied.Marked
