import ActualNativeSameLabelPathLineJet432

namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {I J K Read:Type}

abbrev ActualNativeRealColorEnvelope432:=Matrix (Fin 3) (Fin 3) ℝ

def actualNativeEnvelopeComplex432(a:ActualNativeRealColorEnvelope432):ActualColorBlock :=
  fun c d=>(a c d:ℂ)

theorem actualNativeEnvelopeComplexMul432(a b:ActualNativeRealColorEnvelope432):
    actualNativeEnvelopeComplex432 (a*b)=actualNativeEnvelopeComplex432 a*actualNativeEnvelopeComplex432 b:=by
  ext c d
  simp [actualNativeEnvelopeComplex432,Matrix.mul_apply]

theorem actualNativeEnvelopeComplexAdd432(a b:ActualNativeRealColorEnvelope432):
    actualNativeEnvelopeComplex432 (a+b)=actualNativeEnvelopeComplex432 a+actualNativeEnvelopeComplex432 b:=by
  ext c d
  simp [actualNativeEnvelopeComplex432,Matrix.add_apply]

theorem actualNativeEnvelopeComplexTwo432(a:ActualNativeRealColorEnvelope432):
    actualNativeEnvelopeComplex432 ((2:ℝ)•a)=(2:ℂ)•actualNativeEnvelopeComplex432 a:=by
  ext c d
  simp [actualNativeEnvelopeComplex432,Matrix.smul_apply,smul_eq_mul]

theorem actualNativeColorAbsMulEnvelope432(A B:ActualColorBlock)(a b:ActualNativeRealColorEnvelope432)
    (ha:∀c d,‖A c d‖≤a c d)(hb:∀c d,‖B c d‖≤b c d)(c d:Fin 3):
    ‖(A*B) c d‖≤(a*b) c d:=by
  simp only [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _=>?_ )
  rw [norm_mul]
  exact mul_le_mul (ha c e) (hb e d) (norm_nonneg _) ((norm_nonneg _).trans (ha c e))

/-- Fixed common numerical value/line-jet envelopes on the original label
family. They do not depend on the physical v or a unit direction. -/
structure ActualNativeCommonPathJetEnvelope432 (A:ActualCountableColorPath I J Read) where
  e0 : ∀i j,A.Path i j→ActualNativeRealColorEnvelope432
  e1 : ∀i j,A.Path i j→ActualNativeRealColorEnvelope432
  e2 : ∀i j,A.Path i j→ActualNativeRealColorEnvelope432
  pos0 : ∀i j p c d,0≤e0 i j p c d
  pos1 : ∀i j p c d,0≤e1 i j p c d
  pos2 : ∀i j p c d,0≤e2 i j p c d

def actualNativePathEnvelopePriceBank432(A:ActualCountableColorPath I J Read)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432):ActualCountableColorPath I J Read :=
  actualNativePathWithCoeff432 A (fun i j p=>actualNativeEnvelopeComplex432 (f i j p))

def actualNativePathCommonJetMul432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (a:ActualNativeCommonPathJetEnvelope432 A)(b:ActualNativeCommonPathJetEnvelope432 B):
    ActualNativeCommonPathJetEnvelope432 (A.mul B) where
  e0 i k p:=a.e0 i p.1 p.2.1*b.e0 p.1 k p.2.2
  e1 i k p:=a.e1 i p.1 p.2.1*b.e0 p.1 k p.2.2+a.e0 i p.1 p.2.1*b.e1 p.1 k p.2.2
  e2 i k p:=a.e2 i p.1 p.2.1*b.e0 p.1 k p.2.2+
    (2:ℝ)•(a.e1 i p.1 p.2.1*b.e1 p.1 k p.2.2)+a.e0 i p.1 p.2.1*b.e2 p.1 k p.2.2
  pos0 i k p c d:=by
    simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun e _=>mul_nonneg (a.pos0 _ _ _ _ _) (b.pos0 _ _ _ _ _)
  pos1 i k p c d:=by
    simp only [Matrix.mul_apply,Matrix.add_apply]
    exact add_nonneg
      (Finset.sum_nonneg fun e _=>mul_nonneg (a.pos1 _ _ _ _ _) (b.pos0 _ _ _ _ _))
      (Finset.sum_nonneg fun e _=>mul_nonneg (a.pos0 _ _ _ _ _) (b.pos1 _ _ _ _ _))
  pos2 i k p c d:=by
    simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun e _=>mul_nonneg (a.pos2 _ _ _ _ _) (b.pos0 _ _ _ _ _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _=>mul_nonneg (a.pos1 _ _ _ _ _) (b.pos1 _ _ _ _ _))))
      (Finset.sum_nonneg fun e _=>mul_nonneg (a.pos0 _ _ _ _ _) (b.pos2 _ _ _ _ _))

/-- Pointwise value and true line-jet bounds propagate along the exact
original product occurrence, with one positive Leibniz envelope. -/
theorem actualNativePathCommonJetMulPointwise432
    (A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:ActualNativePathLine432 A)(g:ActualNativePathLine432 B)
    (hf:actualNativePathLineC2_432 A f)(hg:actualNativePathLineC2_432 B g)
    (a:ActualNativeCommonPathJetEnvelope432 A)(b:ActualNativeCommonPathJetEnvelope432 B)(t:ℝ)
    (ha0:∀i j p c d,‖f i j p t c d‖≤a.e0 i j p c d)
    (hb0:∀i j p c d,‖g i j p t c d‖≤b.e0 i j p c d)
    (ha1:∀i j p c d,‖(actualNativePathLineD1_432 A f t).coeff i j p c d‖≤a.e1 i j p c d)
    (hb1:∀i j p c d,‖(actualNativePathLineD1_432 B g t).coeff i j p c d‖≤b.e1 i j p c d)
    (ha2:∀i j p c d,‖(actualNativePathLineD2_432 A f t).coeff i j p c d‖≤a.e2 i j p c d)
    (hb2:∀i j p c d,‖(actualNativePathLineD2_432 B g t).coeff i j p c d‖≤b.e2 i j p c d)
    (i:I)(k:K)(p:(A.mul B).Path i k)(c d:Fin 3):
    let C:=actualNativePathCommonJetMul432 A B a b
    ‖actualNativePathLineMul432 A B f g i k p t c d‖≤C.e0 i k p c d ∧
    ‖(actualNativePathLineD1_432 (A.mul B) (actualNativePathLineMul432 A B f g) t).coeff i k p c d‖≤C.e1 i k p c d ∧
    ‖(actualNativePathLineD2_432 (A.mul B) (actualNativePathLineMul432 A B f g) t).coeff i k p c d‖≤C.e2 i k p c d:=by
  dsimp only [actualNativePathCommonJetMul432,actualNativePathLineMul432]
  constructor
  · exact actualNativeColorAbsMulEnvelope432 _ _ _ _ (ha0 i p.1 p.2.1) (hb0 p.1 k p.2.2) c d
  constructor
  · rw [actualNativePathLineMulD1_432 A B f g hf hg t i k p]
    simp only [Matrix.add_apply]
    exact (norm_add_le _ _).trans (add_le_add
      (actualNativeColorAbsMulEnvelope432 _ _ _ _ (ha1 i p.1 p.2.1) (hb0 p.1 k p.2.2) c d)
      (actualNativeColorAbsMulEnvelope432 _ _ _ _ (ha0 i p.1 p.2.1) (hb1 p.1 k p.2.2) c d))
  · rw [actualNativePathLineMulD2_432 A B f g hf hg t i k p]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact actualNativeColorAbsMulEnvelope432 _ _ _ _ (ha2 i p.1 p.2.1) (hb0 p.1 k p.2.2) c d
    · rw [norm_mul,Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (actualNativeColorAbsMulEnvelope432 _ _ _ _ (ha1 i p.1 p.2.1) (hb1 p.1 k p.2.2) c d) (by norm_num : (0:ℝ)≤2)
    · exact actualNativeColorAbsMulEnvelope432 _ _ _ _ (ha0 i p.1 p.2.1) (hb2 p.1 k p.2.2) c d

theorem actualNativePathEnvelopeMulBank432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (a:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)(b:∀j k,B.Path j k→ActualNativeRealColorEnvelope432):
    actualNativePathEnvelopePriceBank432 (A.mul B) (fun i k p=>a i p.1 p.2.1*b p.1 k p.2.2)=
      (actualNativePathEnvelopePriceBank432 A a).mul (actualNativePathEnvelopePriceBank432 B b):=by
  unfold actualNativePathEnvelopePriceBank432
  have h : (fun (i:I)(k:K)(p:(A.mul B).Path i k)=>actualNativeEnvelopeComplex432 (a i p.1 p.2.1*b p.1 k p.2.2))=
      (fun i k p=>actualNativeEnvelopeComplex432 (a i p.1 p.2.1)*actualNativeEnvelopeComplex432 (b p.1 k p.2.2)):=by
    funext i k p
    exact actualNativeEnvelopeComplexMul432 _ _
  rw [h]
  rfl

/-- Row and column price of the positive common bank, never a
supremum of a field-dependent signed sum. -/
def ActualNativePathBudget432(A:ActualCountableColorPath I J Read)(a:ℝ≥0∞):Prop :=
  (∀i,actualOldNativeColorPathRowPrice432 A i≤a)∧
  (∀j,actualOldNativeColorPathColPrice432 A j≤a)

theorem actualNativePathBudgetMul432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (a b:ℝ≥0∞)(ha:ActualNativePathBudget432 A a)(hb:ActualNativePathBudget432 B b):
    ActualNativePathBudget432 (A.mul B) (a*b):=by
  constructor
  · intro i
    exact (actualOldNativeColorPathRowMulPrice432 A B b hb.1 i).trans (mul_le_mul_right' (ha.1 i) b)
  · intro k
    exact (actualOldNativeColorPathColMulPrice432 A B a ha.2 k).trans (mul_le_mul_left' (hb.2 k) a)

theorem actualNativePathEnvelopeAddBudget432(A:ActualCountableColorPath I J Read)
    (f g:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)(a b:ℝ≥0∞)
    (ha:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A f) a)
    (hb:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A g) b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A (fun i j p=>f i j p+g i j p)) (a+b):=by
  constructor
  · intro i
    unfold actualNativePathEnvelopePriceBank432
    simp only [actualNativeEnvelopeComplexAdd432]
    exact (actualNativeSameLabelAddRowPrice432 A (fun i j p=>actualNativeEnvelopeComplex432 (f i j p))
      (fun i j p=>actualNativeEnvelopeComplex432 (g i j p)) i).trans (add_le_add (ha.1 i) (hb.1 i))
  · intro j
    unfold actualNativePathEnvelopePriceBank432
    simp only [actualNativeEnvelopeComplexAdd432]
    exact (actualNativeSameLabelAddColPrice432 A (fun i j p=>actualNativeEnvelopeComplex432 (f i j p))
      (fun i j p=>actualNativeEnvelopeComplex432 (g i j p)) j).trans (add_le_add (ha.2 j) (hb.2 j))

theorem actualNativePathEnvelopeTwoBudget432(A:ActualCountableColorPath I J Read)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)(a:ℝ≥0∞)
    (ha:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A f) a):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A (fun i j p=>(2:ℝ)•f i j p)) (2*a):=by
  have h : actualNativePathEnvelopePriceBank432 A (fun i j p=>(2:ℝ)•f i j p)=
      (actualNativePathEnvelopePriceBank432 A f).scale (2:ℂ):=by
    unfold actualNativePathEnvelopePriceBank432
    simp only [actualNativeEnvelopeComplexTwo432]
    rfl
  rw [h]
  constructor
  · intro i
    rw [actualOldNativeColorPathScaleRowPrice432]
    norm_num [Complex.norm_ofNat]
    exact mul_le_mul_left' (ha.1 i) 2
  · intro j
    rw [actualOldNativeColorPathScaleColPrice432]
    norm_num [Complex.norm_ofNat]
    exact mul_le_mul_left' (ha.2 j) 2

theorem actualNativePathEnvelopeMulBudget432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)
    (g:∀j k,B.Path j k→ActualNativeRealColorEnvelope432)(a b:ℝ≥0∞)
    (ha:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A f) a)
    (hb:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B g) b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.mul B)
      (fun i k p=>f i p.1 p.2.1*g p.1 k p.2.2)) (a*b):=by
  rw [actualNativePathEnvelopeMulBank432]
  exact actualNativePathBudgetMul432 _ _ a b ha hb

theorem actualNativePathCommonJetMulBudget432
    (A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (a:ActualNativeCommonPathJetEnvelope432 A)(b:ActualNativeCommonPathJetEnvelope432 B)
    (q r q1 r1 q2 r2:ℝ≥0∞)
    (ha0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A a.e0) q)
    (hb0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B b.e0) r)
    (ha1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A a.e1) q1)
    (hb1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B b.e1) r1)
    (ha2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A a.e2) q2)
    (hb2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B b.e2) r2):
    let C:=actualNativePathCommonJetMul432 A B a b
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.mul B) C.e0) (q*r)∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.mul B) C.e1) (q1*r+q*r1)∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.mul B) C.e2) (q2*r+2*(q1*r1)+q*r2):=by
  dsimp only [actualNativePathCommonJetMul432]
  constructor
  · exact actualNativePathEnvelopeMulBudget432 A B _ _ _ _ ha0 hb0
  constructor
  · apply actualNativePathEnvelopeAddBudget432
    · exact actualNativePathEnvelopeMulBudget432 A B _ _ _ _ ha1 hb0
    · exact actualNativePathEnvelopeMulBudget432 A B _ _ _ _ ha0 hb1
  · apply actualNativePathEnvelopeAddBudget432
    · apply actualNativePathEnvelopeAddBudget432
      · exact actualNativePathEnvelopeMulBudget432 A B _ _ _ _ ha2 hb0
      · apply actualNativePathEnvelopeTwoBudget432
        exact actualNativePathEnvelopeMulBudget432 A B _ _ _ _ ha1 hb1
    · exact actualNativePathEnvelopeMulBudget432 A B _ _ _ _ ha0 hb2

#print axioms actualNativePathCommonJetMulBudget432
#print axioms actualNativeEnvelopeComplexMul432
#print axioms actualNativeColorAbsMulEnvelope432
#print axioms actualNativePathCommonJetMul432
#print axioms actualNativePathCommonJetMulPointwise432
#print axioms actualNativePathEnvelopeMulBank432
end
end Step17Source.Occupied.Marked
