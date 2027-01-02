import ActualNativeCommonFieldJetClosure432
import ActualNativePathCommonJetSeries432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
variable {I J Read:Type}

def actualNativePathFieldAdd432(A B:ActualCountableColorPath I J Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 B X):ActualNativePathField432 (A.add B) X :=
  fun i j p=>Sum.elim (f i j) (g i j) p
def actualNativePathFieldScale432(A:ActualCountableColorPath I J Read)(f:ActualNativePathField432 A X)(z:ℂ):
    ActualNativePathField432 (A.scale z) X :=
  fun i j p x=>z • f i j p x

def actualNativePathCommonJetAdd432(A B:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 B):
    ActualNativeCommonPathJetEnvelope432 (A.add B) where
  e0 i j p:=Sum.elim (P.e0 i j) (Q.e0 i j) p
  e1 i j p:=Sum.elim (P.e1 i j) (Q.e1 i j) p
  e2 i j p:=Sum.elim (P.e2 i j) (Q.e2 i j) p
  pos0 i j p c d:=by cases p with
    |inl p=>exact P.pos0 i j p c d
    |inr p=>exact Q.pos0 i j p c d
  pos1 i j p c d:=by cases p with
    |inl p=>exact P.pos1 i j p c d
    |inr p=>exact Q.pos1 i j p c d
  pos2 i j p c d:=by cases p with
    |inl p=>exact P.pos2 i j p c d
    |inr p=>exact Q.pos2 i j p c d

def actualNativePathCommonJetScale432(A:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(z:ℂ):
    ActualNativeCommonPathJetEnvelope432 (A.scale z) where
  e0 i j p:=‖z‖ • P.e0 i j p
  e1 i j p:=‖z‖ • P.e1 i j p
  e2 i j p:=‖z‖ • P.e2 i j p
  pos0 i j p c d:=mul_nonneg (norm_nonneg _) (P.pos0 i j p c d)
  pos1 i j p c d:=mul_nonneg (norm_nonneg _) (P.pos1 i j p c d)
  pos2 i j p c d:=mul_nonneg (norm_nonneg _) (P.pos2 i j p c d)

namespace ActualNativeCommonFieldJetBound432
theorem add {A B:ActualCountableColorPath I J Read}
    {f:ActualNativePathField432 A X}{g:ActualNativePathField432 B X}
    {P:ActualNativeCommonPathJetEnvelope432 A}{Q:ActualNativeCommonPathJetEnvelope432 B}{s:Set X}
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(hg:ActualNativeCommonFieldJetBound432 B g Q s):
    ActualNativeCommonFieldJetBound432 (A.add B) (actualNativePathFieldAdd432 A B f g)
      (actualNativePathCommonJetAdd432 A B P Q) s:=by
  constructor
  · intro i j p c d
    cases p with
    |inl p=>exact hf.smooth i j p c d
    |inr p=>exact hg.smooth i j p c d
  · intro i j p c d x hx
    cases p with
    |inl p=>exact hf.value i j p c d x hx
    |inr p=>exact hg.value i j p c d x hx
  · intro i j p c d x hx u hu
    cases p with
    |inl p=>exact hf.first i j p c d x hx u hu
    |inr p=>exact hg.first i j p c d x hx u hu
  · intro i j p c d x hx u hu
    cases p with
    |inl p=>exact hf.second i j p c d x hx u hu
    |inr p=>exact hg.second i j p c d x hx u hu

theorem scale {A:ActualCountableColorPath I J Read}
    {f:ActualNativePathField432 A X}{P:ActualNativeCommonPathJetEnvelope432 A}{s:Set X}
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(z:ℂ):
    ActualNativeCommonFieldJetBound432 (A.scale z) (actualNativePathFieldScale432 A f z)
      (actualNativePathCommonJetScale432 A P z) s:=by
  constructor
  · intro i j p c d
    simp only [actualNativePathFieldScale432,Matrix.smul_apply,smul_eq_mul]
    exact contDiff_const.mul (hf.smooth i j p c d)
  · intro i j p c d x hx
    simp only [actualNativePathFieldScale432,actualNativePathCommonJetScale432,Matrix.smul_apply,smul_eq_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.value i j p c d x hx) (norm_nonneg _)
  · intro i j p c d x hx u hu
    simp only [actualNativePathFieldScale432,actualNativePathCommonJetScale432,Matrix.smul_apply,smul_eq_mul]
    rw [deriv_const_mul_field,norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.first i j p c d x hx u hu) (norm_nonneg _)
  · intro i j p c d x hx u hu
    simp only [actualNativePathFieldScale432,actualNativePathCommonJetScale432,Matrix.smul_apply,smul_eq_mul]
    rw [iteratedDeriv_const_mul_field,norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.second i j p c d x hx u hu) (norm_nonneg _)

end ActualNativeCommonFieldJetBound432

theorem actualNativePathEnvelopeAddDisjointBank432(A B:ActualCountableColorPath I J Read)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)
    (g:∀i j,B.Path i j→ActualNativeRealColorEnvelope432):
    actualNativePathEnvelopePriceBank432 (A.add B) (fun i j p=>Sum.elim (f i j) (g i j) p)=
      (actualNativePathEnvelopePriceBank432 A f).add (actualNativePathEnvelopePriceBank432 B g):=by
  unfold actualNativePathEnvelopePriceBank432
  have h:(fun (i:I)(j:J)(p:(A.add B).Path i j)=>actualNativeEnvelopeComplex432 (Sum.elim (f i j) (g i j) p))=
      (fun i j p=>Sum.elim (fun q=>actualNativeEnvelopeComplex432 (f i j q))
        (fun q=>actualNativeEnvelopeComplex432 (g i j q)) p):=by
    funext i j p
    cases p <;> rfl
  rw [h]
  rfl

theorem actualNativePathEnvelopeScaleBank432(A:ActualCountableColorPath I J Read)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)(z:ℂ):
    actualNativePathEnvelopePriceBank432 (A.scale z) (fun i j p=>‖z‖ • f i j p)=
      (actualNativePathEnvelopePriceBank432 A f).scale (‖z‖:ℂ):=by
  unfold actualNativePathEnvelopePriceBank432
  have h:(fun (i:I)(j:J)(p:A.Path i j)=>actualNativeEnvelopeComplex432 (‖z‖ • f i j p))=
      (fun i j p=>(‖z‖:ℂ)•actualNativeEnvelopeComplex432 (f i j p)):=by
    funext i j p
    ext c d
    simp [actualNativeEnvelopeComplex432,Matrix.smul_apply,smul_eq_mul]
  change actualNativePathWithCoeff432 A (fun i j p=>actualNativeEnvelopeComplex432 (‖z‖ • f i j p))=
    actualNativePathWithCoeff432 A (fun i j p=>(‖z‖:ℂ)•actualNativeEnvelopeComplex432 (f i j p))
  exact congrArg (actualNativePathWithCoeff432 A) h

theorem actualNativePathEnvelopeAddDisjointBudget432(A B:ActualCountableColorPath I J Read)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)
    (g:∀i j,B.Path i j→ActualNativeRealColorEnvelope432)(a b:ℝ≥0∞)
    (ha:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A f) a)
    (hb:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B g) b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.add B)
      (fun i j p=>Sum.elim (f i j) (g i j) p)) (a+b):=by
  rw [actualNativePathEnvelopeAddDisjointBank432]
  constructor
  · intro i; rw [actualOldNativeColorPathAddRowPrice432]; exact add_le_add (ha.1 i) (hb.1 i)
  · intro j; rw [actualOldNativeColorPathAddColPrice432]; exact add_le_add (ha.2 j) (hb.2 j)

theorem actualNativePathEnvelopeScaleBudget432(A:ActualCountableColorPath I J Read)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)(z:ℂ)(a:ℝ≥0∞)
    (ha:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A f) a):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.scale z)
      (fun i j p=>‖z‖ • f i j p)) (ENNReal.ofReal ‖z‖*a):=by
  rw [actualNativePathEnvelopeScaleBank432]
  constructor
  · intro i
    rw [actualOldNativeColorPathScaleRowPrice432,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_left' (ha.1 i) _
  · intro j
    rw [actualOldNativeColorPathScaleColPrice432,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_left' (ha.2 j) _
#print axioms ActualNativeCommonFieldJetBound432.add
#print axioms ActualNativeCommonFieldJetBound432.scale
#print axioms actualNativePathEnvelopeAddDisjointBudget432
#print axioms actualNativePathEnvelopeScaleBudget432
end
end Step17Source.Occupied.Marked
