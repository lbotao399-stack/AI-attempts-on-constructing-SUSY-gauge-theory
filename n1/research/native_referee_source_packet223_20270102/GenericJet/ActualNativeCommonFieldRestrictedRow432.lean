import ActualNativeCommonFieldAdj432
import ActualOldNativePhysicalWickPrimitiveAlgebra432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J K U Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

def actualNativePathRestrictRows432(A:ActualCountableColorPath I J Read)(e:U↪I):ActualCountableColorPath U J Read where
  Path i j:=A.Path (e i) j
  coeff i j:=A.coeff (e i) j
  lift i j:=A.lift (e i) j
  reads i j:=A.reads (e i) j
  weight i j:=A.weight (e i) j
  weight_nonneg i j:=A.weight_nonneg (e i) j

def actualNativePathFieldRestrictRows432(A:ActualCountableColorPath I J Read)(e:U↪I)(f:ActualNativePathField432 A X):
    ActualNativePathField432 (actualNativePathRestrictRows432 A e) X:=fun i j p x=>f (e i) j p x

def actualNativePathCommonJetRestrictRows432(A:ActualCountableColorPath I J Read)(e:U↪I)(P:ActualNativeCommonPathJetEnvelope432 A):
    ActualNativeCommonPathJetEnvelope432 (actualNativePathRestrictRows432 A e) where
  e0 i j:=P.e0 (e i) j
  e1 i j:=P.e1 (e i) j
  e2 i j:=P.e2 (e i) j
  pos0 i j:=P.pos0 (e i) j
  pos1 i j:=P.pos1 (e i) j
  pos2 i j:=P.pos2 (e i) j

def actualNativePathFieldRow432(A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 B X):ActualNativePathField432 (A.row B) X:=
  fun i j=>match i with
    | .inl q=>f q j
    | .inr q=>g q j

def actualNativePathCommonJetRow432(A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 B):ActualNativeCommonPathJetEnvelope432 (A.row B) where
  e0 i j:=match i with | .inl q=>P.e0 q j | .inr q=>Q.e0 q j
  e1 i j:=match i with | .inl q=>P.e1 q j | .inr q=>Q.e1 q j
  e2 i j:=match i with | .inl q=>P.e2 q j | .inr q=>Q.e2 q j
  pos0 i j:=by cases i with | inl q=>exact P.pos0 q j | inr q=>exact Q.pos0 q j
  pos1 i j:=by cases i with | inl q=>exact P.pos1 q j | inr q=>exact Q.pos1 q j
  pos2 i j:=by cases i with | inl q=>exact P.pos2 q j | inr q=>exact Q.pos2 q j

namespace ActualNativeCommonFieldJetBound432

theorem restrictRows {A:ActualCountableColorPath I J Read}{f:ActualNativePathField432 A X}
    {P:ActualNativeCommonPathJetEnvelope432 A}{s:Set X}(hf:ActualNativeCommonFieldJetBound432 A f P s)(e:U↪I):
    ActualNativeCommonFieldJetBound432 (actualNativePathRestrictRows432 A e) (actualNativePathFieldRestrictRows432 A e f) (actualNativePathCommonJetRestrictRows432 A e P) s:=by
  exact ⟨fun i=>hf.smooth (e i),fun i=>hf.value (e i),fun i=>hf.first (e i),fun i=>hf.second (e i)⟩

theorem row {A:ActualCountableColorPath I K Read}{B:ActualCountableColorPath J K Read}
    {f:ActualNativePathField432 A X}{g:ActualNativePathField432 B X}
    {P:ActualNativeCommonPathJetEnvelope432 A}{Q:ActualNativeCommonPathJetEnvelope432 B}{s:Set X}
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(hg:ActualNativeCommonFieldJetBound432 B g Q s):
    ActualNativeCommonFieldJetBound432 (A.row B) (actualNativePathFieldRow432 A B f g) (actualNativePathCommonJetRow432 A B P Q) s:=by
  constructor
  · intro i; cases i with | inl p=>exact hf.smooth p | inr p=>exact hg.smooth p
  · intro i; cases i with | inl p=>exact hf.value p | inr p=>exact hg.value p
  · intro i; cases i with | inl p=>exact hf.first p | inr p=>exact hg.first p
  · intro i; cases i with | inl p=>exact hf.second p | inr p=>exact hg.second p
end ActualNativeCommonFieldJetBound432

theorem actualNativePathEnvelopeRestrictRowsBudget432(A:ActualCountableColorPath I J Read)(e:U↪I)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)(b:ℝ≥0∞)
    (hb:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A f) b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (actualNativePathRestrictRows432 A e) (fun i j=>f (e i) j)) b:=by
  constructor
  · rintro ⟨i,c⟩
    exact hb.1 (e i,c)
  · intro j
    let e':U×Fin 3→I×Fin 3:=fun p=>(e p.1,p.2)
    have he:Function.Injective e':=by
      intro p q h
      exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun r:I×Fin 3=>r.2) h)
    change (∑'i:U×Fin 3,actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A f) (e' i) j)≤b
    exact (ENNReal.tsum_comp_le_tsum_of_injective he _).trans (hb.2 j)

theorem actualNativePathEnvelopeRowBudget432(A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)(g:∀i j,B.Path i j→ActualNativeRealColorEnvelope432)
    (a b:ℝ≥0∞)(ha:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A f) a)
    (hb:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B g) b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.row B) (fun i j=>match i with | .inl p=>f p j | .inr p=>g p j)) (a+b):=by
  constructor
  · rintro ⟨i,c⟩
    cases i with
    | inl i=>exact (ha.1 (i,c)).trans le_self_add
    | inr i=>exact (hb.1 (i,c)).trans le_add_self
  · intro j
    unfold actualOldNativeColorPathColPrice432
    rw [←(Equiv.sumProdDistrib I J (Fin 3)).symm.tsum_eq]
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact add_le_add (ha.2 j) (hb.2 j)

theorem actualNativePathFieldAtRestrictRows432(A:ActualCountableColorPath I J Read)(e:U↪I)(f:ActualNativePathField432 A X)(x:X):
    actualNativePathFieldAt432 (actualNativePathRestrictRows432 A e) (actualNativePathFieldRestrictRows432 A e f) x=
      actualNativePathRestrictRows432 (actualNativePathFieldAt432 A f x) e:=rfl

theorem actualNativePathFieldAtRow432(A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 B X)(x:X):
    actualNativePathFieldAt432 (A.row B) (actualNativePathFieldRow432 A B f g) x=
      (actualNativePathFieldAt432 A f x).row (actualNativePathFieldAt432 B g x):=by
  change actualNativePathWithCoeff432 (A.row B) (fun i j p=>actualNativePathFieldRow432 A B f g i j p x)=
    actualNativePathWithCoeff432 (A.row B) (fun i j=>match i with | .inl q=>fun p=>f q j p x | .inr q=>fun p=>g q j p x)
  apply congrArg (actualNativePathWithCoeff432 (A.row B))
  funext i j p
  cases i <;> rfl
#print axioms ActualNativeCommonFieldJetBound432.restrictRows
#print axioms ActualNativeCommonFieldJetBound432.row
#print axioms actualNativePathEnvelopeRestrictRowsBudget432
#print axioms actualNativePathEnvelopeRowBudget432
#print axioms actualNativePathFieldAtRow432
end
end Step17Source.Occupied.Marked
