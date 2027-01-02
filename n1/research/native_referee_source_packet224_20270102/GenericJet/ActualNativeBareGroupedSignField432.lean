import ActualNativeBareGroupedSignJetBudget432
import ActualNativePathFieldEvaluation432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {I Read X:Type}[DecidableEq I][NormedAddCommGroup X][NormedSpace ℝ X]

def actualNativePathIfField432(p:Prop)[dp:Decidable p](A B:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 B X):ActualNativePathField432 (if p then A else B) X:=match dp with
  | .isTrue hp=>f
  | .isFalse hp=>g

def actualNativePathZeroField432:ActualNativePathField432 (ActualCountableColorPath.zero:ActualCountableColorPath I I Read) X:=
  fun _ _ p=>p.elim

namespace ActualNativeCommonFieldJetBound432

theorem zero(s:Set X):ActualNativeCommonFieldJetBound432 (ActualCountableColorPath.zero:ActualCountableColorPath I I Read)
    actualNativePathZeroField432 actualNativePathZeroCommonEnvelope432 s:=by
  constructor <;> intro i j p <;> exact p.elim

theorem conditional(p:Prop)[dp:Decidable p]{A B:ActualCountableColorPath I I Read}{f:ActualNativePathField432 A X}{g:ActualNativePathField432 B X}
    {P:ActualNativeCommonPathJetEnvelope432 A}{Q:ActualNativeCommonPathJetEnvelope432 B}{s:Set X}
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(hg:ActualNativeCommonFieldJetBound432 B g Q s):
    ActualNativeCommonFieldJetBound432 (if p then A else B) (actualNativePathIfField432 p A B f g)
      (actualNativePathIfEnvelope432 p A B P Q) s:=by
  cases dp with
  | isTrue h=>exact hf
  | isFalse h=>exact hg
end ActualNativeCommonFieldJetBound432

theorem actualNativePathFieldAtIf432(p:Prop)[dp:Decidable p](A B:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 B X)(x:X):
    actualNativePathFieldAt432 (if p then A else B) (actualNativePathIfField432 p A B f g) x=
      if p then actualNativePathFieldAt432 A f x else actualNativePathFieldAt432 B g x:=by
  cases dp <;> rfl

theorem actualNativePathFieldAtZero432(x:X):
    actualNativePathFieldAt432 (ActualCountableColorPath.zero:ActualCountableColorPath I I Read) actualNativePathZeroField432 x=ActualCountableColorPath.zero:=by
  unfold actualNativePathFieldAt432 actualNativePathWithCoeff432 ActualCountableColorPath.zero
  congr 1
  funext i j p
  exact p.elim

def actualNativeBareGroupedTermField432(D T:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 D X)(g:ActualNativePathField432 T X)(k j r:ℕ):
    ActualNativePathField432 (actualNativeBareGroupedTerm432 D T k j r) X:=
  actualNativePathIfField432 (r<k) ((D.pow j).mul (T.pow r)) ActualCountableColorPath.zero
    (actualNativePathFieldMul432 (D.pow j) (T.pow r) (actualNativePathFieldPow432 D f j) (actualNativePathFieldPow432 T g r)) actualNativePathZeroField432

def actualNativeBareGroupedInnerField432(D T:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 D X)(g:ActualNativePathField432 T X)(k j:ℕ):
    ActualNativePathField432 (actualNativeBareGroupedInner432 D T k j) X:=
  actualNativePathFieldSeries432 (actualNativeBareGroupedTerm432 D T k j) (fun r=>(signCoeff (j*k+r):ℂ))
    (actualNativeBareGroupedTermField432 D T f g k j)

def actualNativeBareGroupedSignField432(D T:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 D X)(g:ActualNativePathField432 T X)(k:ℕ):ActualNativePathField432 (actualNativeBareGroupedSign432 D T k) X:=
  actualNativePathFieldSeries432 (actualNativeBareGroupedInner432 D T k) (fun _=>1) (actualNativeBareGroupedInnerField432 D T f g k)

theorem actualNativeBareGroupedTermFieldBound432(D T:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 D X)(g:ActualNativePathField432 T X)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)(s:Set X)
    (hf:ActualNativeCommonFieldJetBound432 D f P s)(hg:ActualNativeCommonFieldJetBound432 T g Q s)(k j r:ℕ):
    ActualNativeCommonFieldJetBound432 (actualNativeBareGroupedTerm432 D T k j r) (actualNativeBareGroupedTermField432 D T f g k j r)
      (actualNativeBareGroupedTermEnvelope432 D T P Q k j r) s:=
  ActualNativeCommonFieldJetBound432.conditional (r<k) ((hf.pow j).mul (hg.pow r)) (ActualNativeCommonFieldJetBound432.zero s)

theorem actualNativeBareGroupedInnerFieldBound432(D T:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 D X)(g:ActualNativePathField432 T X)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)(s:Set X)
    (hf:ActualNativeCommonFieldJetBound432 D f P s)(hg:ActualNativeCommonFieldJetBound432 T g Q s)(k j:ℕ):
    ActualNativeCommonFieldJetBound432 (actualNativeBareGroupedInner432 D T k j) (actualNativeBareGroupedInnerField432 D T f g k j)
      (actualNativeBareGroupedInnerEnvelope432 D T P Q k j) s:=
  ActualNativeCommonFieldJetBound432.series _ _ _ _ s (fun r=>actualNativeBareGroupedTermFieldBound432 D T f g P Q s hf hg k j r)

theorem actualNativeBareGroupedSignFieldBound432(D T:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 D X)(g:ActualNativePathField432 T X)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)(s:Set X)
    (hf:ActualNativeCommonFieldJetBound432 D f P s)(hg:ActualNativeCommonFieldJetBound432 T g Q s)(k:ℕ):
    ActualNativeCommonFieldJetBound432 (actualNativeBareGroupedSign432 D T k) (actualNativeBareGroupedSignField432 D T f g k)
      (actualNativeBareGroupedSignEnvelope432 D T P Q k) s:=
  ActualNativeCommonFieldJetBound432.series _ _ _ _ s (fun j=>actualNativeBareGroupedInnerFieldBound432 D T f g P Q s hf hg k j)

theorem actualNativeBareGroupedTermFieldAt432(D T:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 D X)(g:ActualNativePathField432 T X)(k j r:ℕ)(x:X):
    actualNativePathFieldAt432 (actualNativeBareGroupedTerm432 D T k j r) (actualNativeBareGroupedTermField432 D T f g k j r) x=
      actualNativeBareGroupedTerm432 (actualNativePathFieldAt432 D f x) (actualNativePathFieldAt432 T g x) k j r:=by
  unfold actualNativeBareGroupedTermField432 actualNativeBareGroupedTerm432
  rw [actualNativePathFieldAtIf432,actualNativePathFieldAtMul432,actualNativePathFieldAtPow432,actualNativePathFieldAtPow432,actualNativePathFieldAtZero432]

theorem actualNativeBareGroupedInnerFieldAt432(D T:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 D X)(g:ActualNativePathField432 T X)(k j:ℕ)(x:X):
    actualNativePathFieldAt432 (actualNativeBareGroupedInner432 D T k j) (actualNativeBareGroupedInnerField432 D T f g k j) x=
      actualNativeBareGroupedInner432 (actualNativePathFieldAt432 D f x) (actualNativePathFieldAt432 T g x) k j:=by
  unfold actualNativeBareGroupedInnerField432 actualNativeBareGroupedInner432
  rw [actualNativePathFieldAtSeries432]
  congr 1
  funext r
  exact actualNativeBareGroupedTermFieldAt432 D T f g k j r x

theorem actualNativeBareGroupedSignFieldAt432(D T:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 D X)(g:ActualNativePathField432 T X)(k:ℕ)(x:X):
    actualNativePathFieldAt432 (actualNativeBareGroupedSign432 D T k) (actualNativeBareGroupedSignField432 D T f g k) x=
      actualNativeBareGroupedSign432 (actualNativePathFieldAt432 D f x) (actualNativePathFieldAt432 T g x) k:=by
  unfold actualNativeBareGroupedSignField432 actualNativeBareGroupedSign432
  rw [actualNativePathFieldAtSeries432]
  congr 1
  funext j
  exact actualNativeBareGroupedInnerFieldAt432 D T f g k j x
#print axioms actualNativeBareGroupedSignFieldBound432
#print axioms actualNativeBareGroupedSignFieldAt432
end
end Step17Source.Occupied.Marked
