import ActualNativePhysicalAFAGEvaluated432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J K Read:Type}

/-- Three separate exact common positive label budget values. -/
abbrev ActualNativeJetTriple432:=ℝ≥0∞×ℝ≥0∞×ℝ≥0∞
namespace ActualNativeJetTriple432
def add (a b:ActualNativeJetTriple432):ActualNativeJetTriple432:=(a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def mul (a b:ActualNativeJetTriple432):ActualNativeJetTriple432:=(a.1*b.1,a.2.1*b.1+a.1*b.2.1,a.2.2*b.1+2*(a.2.1*b.2.1)+a.1*b.2.2)
def scale (a:ActualNativeJetTriple432)(z:ℂ):ActualNativeJetTriple432:=(ENNReal.ofReal ‖z‖*a.1,ENNReal.ofReal ‖z‖*a.2.1,ENNReal.ofReal ‖z‖*a.2.2)
def one:ActualNativeJetTriple432:=(1,0,0)
def Finite (a:ActualNativeJetTriple432):Prop:=a.1≠⊤∧a.2.1≠⊤∧a.2.2≠⊤
theorem finite_add {a b:ActualNativeJetTriple432}(ha:a.Finite)(hb:b.Finite):(a.add b).Finite:=by
  obtain ⟨ha0,ha1,ha2⟩:=ha; obtain ⟨hb0,hb1,hb2⟩:=hb; dsimp [Finite,add]; refine ⟨?_,?_,?_⟩ <;> finiteness
theorem finite_mul {a b:ActualNativeJetTriple432}(ha:a.Finite)(hb:b.Finite):(a.mul b).Finite:=by
  obtain ⟨ha0,ha1,ha2⟩:=ha; obtain ⟨hb0,hb1,hb2⟩:=hb; dsimp [Finite,mul]; refine ⟨?_,?_,?_⟩ <;> finiteness
theorem finite_scale {a:ActualNativeJetTriple432}(ha:a.Finite)(z:ℂ):(a.scale z).Finite:=by
  obtain ⟨ha0,ha1,ha2⟩:=ha; dsimp [Finite,scale]; refine ⟨?_,?_,?_⟩ <;> finiteness
theorem finite_one:one.Finite:=by norm_num [Finite,one]
end ActualNativeJetTriple432

structure ActualNativePathJetBudgetTriple432(A:ActualCountableColorPath I J Read)(P:ActualNativeCommonPathJetEnvelope432 A)(b:ActualNativeJetTriple432):Prop where
  value : ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) b.1
  first : ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) b.2.1
  second : ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e2) b.2.2
namespace ActualNativePathJetBudgetTriple432

theorem mul {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    {P:ActualNativeCommonPathJetEnvelope432 A}{Q:ActualNativeCommonPathJetEnvelope432 B}{a b:ActualNativeJetTriple432}
    (ha:ActualNativePathJetBudgetTriple432 A P a)(hb:ActualNativePathJetBudgetTriple432 B Q b):
    ActualNativePathJetBudgetTriple432 (A.mul B) (actualNativePathCommonJetMul432 A B P Q) (a.mul b):=by
  have h:=actualNativePathCommonJetMulBudget432 A B P Q a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2 ha.value hb.value ha.first hb.first ha.second hb.second
  exact ⟨h.1,h.2.1,h.2.2⟩

theorem add {A B:ActualCountableColorPath I J Read}{P:ActualNativeCommonPathJetEnvelope432 A}{Q:ActualNativeCommonPathJetEnvelope432 B}{a b:ActualNativeJetTriple432}
    (ha:ActualNativePathJetBudgetTriple432 A P a)(hb:ActualNativePathJetBudgetTriple432 B Q b):
    ActualNativePathJetBudgetTriple432 (A.add B) (actualNativePathCommonJetAdd432 A B P Q) (a.add b):=
  ⟨actualNativePathEnvelopeAddDisjointBudget432 A B P.e0 Q.e0 _ _ ha.value hb.value,
    actualNativePathEnvelopeAddDisjointBudget432 A B P.e1 Q.e1 _ _ ha.first hb.first,
    actualNativePathEnvelopeAddDisjointBudget432 A B P.e2 Q.e2 _ _ ha.second hb.second⟩

theorem scale {A:ActualCountableColorPath I J Read}{P:ActualNativeCommonPathJetEnvelope432 A}{a:ActualNativeJetTriple432}
    (ha:ActualNativePathJetBudgetTriple432 A P a)(z:ℂ):
    ActualNativePathJetBudgetTriple432 (A.scale z) (actualNativePathCommonJetScale432 A P z) (a.scale z):=
  ⟨actualNativePathEnvelopeScaleBudget432 A P.e0 z _ ha.value,
    actualNativePathEnvelopeScaleBudget432 A P.e1 z _ ha.first,
    actualNativePathEnvelopeScaleBudget432 A P.e2 z _ ha.second⟩

theorem adj {A:ActualCountableColorPath I J Read}{P:ActualNativeCommonPathJetEnvelope432 A}{a:ActualNativeJetTriple432}
    (ha:ActualNativePathJetBudgetTriple432 A P a):ActualNativePathJetBudgetTriple432 A.adj (actualNativePathCommonJetAdj432 A P) a:=
  ⟨actualNativePathEnvelopeAdjBudget432 A P.e0 _ ha.value,actualNativePathEnvelopeAdjBudget432 A P.e1 _ ha.first,actualNativePathEnvelopeAdjBudget432 A P.e2 _ ha.second⟩

theorem row {A:ActualCountableColorPath I K Read}{B:ActualCountableColorPath J K Read}{P:ActualNativeCommonPathJetEnvelope432 A}{Q:ActualNativeCommonPathJetEnvelope432 B}{a b:ActualNativeJetTriple432}
    (ha:ActualNativePathJetBudgetTriple432 A P a)(hb:ActualNativePathJetBudgetTriple432 B Q b):
    ActualNativePathJetBudgetTriple432 (A.row B) (actualNativePathCommonJetRow432 A B P Q) (a.add b):=
  ⟨actualNativePathEnvelopeRowBudget432 A B P.e0 Q.e0 _ _ ha.value hb.value,
    actualNativePathEnvelopeRowBudget432 A B P.e1 Q.e1 _ _ ha.first hb.first,
    actualNativePathEnvelopeRowBudget432 A B P.e2 Q.e2 _ _ ha.second hb.second⟩

theorem one [DecidableEq I]:ActualNativePathJetBudgetTriple432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read) actualNativePathOneEnvelope432 ActualNativeJetTriple432.one:=by
  have h:=actualNativeIdentityPathEnvelopeBudget432 (I:=I) (Read:=Read)
  exact ⟨h.1,h.2.1,h.2.2⟩
end ActualNativePathJetBudgetTriple432
end
end Step17Source.Occupied.Marked
