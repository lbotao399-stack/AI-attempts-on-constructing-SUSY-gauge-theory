import ActualNativePathCommonJetEnvelope432
import ActualOldNativeBandBinomialSeriesPrice432

namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {I Read:Type}[DecidableEq I]

/-- The identity is the original Unit-path identity, its derivative
banks have that same single label with coefficient exactly zero. -/
def actualNativePathOneEnvelope432:
    ActualNativeCommonPathJetEnvelope432 (ActualCountableColorPath.one : ActualCountableColorPath I I Read) where
  e0 i j _ c d:=if i=j ∧ c=d then 1 else 0
  e1 _ _ _ :=0
  e2 _ _ _ :=0
  pos0 _ _ _ _ _:=by split <;> norm_num
  pos1 _ _ _ _ _:=by simp
  pos2 _ _ _ _ _:=by simp

theorem actualNativePathOneEnvelopeValueBank432:
    actualNativePathEnvelopePriceBank432
      (ActualCountableColorPath.one : ActualCountableColorPath I I Read)
      actualNativePathOneEnvelope432.e0=ActualCountableColorPath.one:=by
  have h: (fun (i j:I)(_ : Unit)=>actualNativeEnvelopeComplex432 (fun c d=>if i=j ∧ c=d then 1 else 0))=
      (fun (i j:I)(_ : Unit)=>if i=j then (1:ActualColorBlock) else 0):=by
    funext i j p
    ext c d
    by_cases hij:i=j <;> by_cases hcd:c=d <;>
      simp [actualNativeEnvelopeComplex432,Matrix.one_apply,hij,hcd]
  change actualNativePathWithCoeff432 (ActualCountableColorPath.one : ActualCountableColorPath I I Read)
    (fun i j (_:Unit)=>actualNativeEnvelopeComplex432 (fun c d=>if i=j ∧ c=d then 1 else 0))=ActualCountableColorPath.one
  rw [h]
  rfl

theorem actualNativePathZeroEnvelopeBudget432(A:ActualCountableColorPath I I Read):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A (fun _ _ _=>0)) 0:=by
  constructor <;> intro i
  · unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
      actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
    simp
  · unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
      actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
    simp

def actualNativePathPowCommonJetEnvelope432(A:ActualCountableColorPath I I Read)
    (E:ActualNativeCommonPathJetEnvelope432 A):∀k:ℕ,ActualNativeCommonPathJetEnvelope432 (A.pow k)
  | 0 =>actualNativePathOneEnvelope432
  | k+1 =>actualNativePathCommonJetMul432 A (A.pow k) E (actualNativePathPowCommonJetEnvelope432 A E k)

/-- Numerical Leibniz recurrence, keeping first and second derivatives
as separate prices instead of fitting an aggregate constant. -/
def actualNativePathJetRecurrence432(q q1 q2:ℝ≥0∞):ℕ→ℝ≥0∞×ℝ≥0∞×ℝ≥0∞
  | 0 =>(1,0,0)
  | k+1 =>let b:=actualNativePathJetRecurrence432 q q1 q2 k
    (q*b.1,q1*b.1+q*b.2.1,q2*b.1+2*(q1*b.2.1)+q*b.2.2)

theorem actualNativePathCommonJetPowBudget432(A:ActualCountableColorPath I I Read)
    (E:ActualNativeCommonPathJetEnvelope432 A)(q q1 q2:ℝ≥0∞)
    (h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e0) q)
    (h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e1) q1)
    (h2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e2) q2):
    ∀k:ℕ,
    let C:=actualNativePathPowCommonJetEnvelope432 A E k
    let b:=actualNativePathJetRecurrence432 q q1 q2 k
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.pow k) C.e0) b.1∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.pow k) C.e1) b.2.1∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A.pow k) C.e2) b.2.2:=by
  intro k
  induction k with
  | zero =>
    dsimp only [actualNativePathPowCommonJetEnvelope432,actualNativePathJetRecurrence432,ActualCountableColorPath.pow]
    constructor
    · rw [actualNativePathOneEnvelopeValueBank432]
      exact ⟨fun i=>le_of_eq (actualOldNativeColorPathOneRowPrice432 i),
        fun j=>le_of_eq (actualOldNativeColorPathOneColPrice432 j)⟩
    · exact ⟨actualNativePathZeroEnvelopeBudget432 _,actualNativePathZeroEnvelopeBudget432 _⟩
  | succ k ih =>
    dsimp only [actualNativePathPowCommonJetEnvelope432,actualNativePathJetRecurrence432,ActualCountableColorPath.pow]
    exact actualNativePathCommonJetMulBudget432 A (A.pow k) E (actualNativePathPowCommonJetEnvelope432 A E k)
      q (actualNativePathJetRecurrence432 q q1 q2 k).1
      q1 (actualNativePathJetRecurrence432 q q1 q2 k).2.1 q2 (actualNativePathJetRecurrence432 q q1 q2 k).2.2
      h0 ih.1 h1 ih.2.1 h2 ih.2.2

/-- A convenient explicit geometric majorant for the original quarter
error. It bounds the polynomial Leibniz factors uniformly in degree,
and is summable with no dependence on the number of sites. -/
theorem actualNativeQuarterPathJetRecurrence432(b c:ℝ≥0∞):
    ∀k:ℕ,
    let r:=actualNativePathJetRecurrence432 (1/4) b c k
    r.1≤(1/2:ℝ≥0∞)^k∧
    r.2.1≤4*b*(1/2:ℝ≥0∞)^k∧
    r.2.2≤(4*c+32*b^2)*(1/2:ℝ≥0∞)^k:=by
  intro k
  induction k with
  | zero =>simp [actualNativePathJetRecurrence432]
  | succ k ih =>
    let g:ℝ≥0∞:=(1/2)^k
    let r:=actualNativePathJetRecurrence432 (1/4) b c k
    change r.1≤g ∧ r.2.1≤4*b*g ∧ r.2.2≤(4*c+32*b^2)*g at ih
    dsimp only [actualNativePathJetRecurrence432]
    rw [show (1/2:ℝ≥0∞)^(k+1)=g*(1/2) by exact pow_succ _ _]
    change (1/4:ℝ≥0∞)*r.1≤g*(1/2) ∧
      b*r.1+(1/4:ℝ≥0∞)*r.2.1≤4*b*(g*(1/2)) ∧
      c*r.1+2*(b*r.2.1)+(1/4:ℝ≥0∞)*r.2.2≤(4*c+32*b^2)*(g*(1/2))
    have hq:(1/4:ℝ≥0∞)≤1/2:=by norm_num
    constructor
    · exact (mul_le_mul' hq ih.1).trans_eq (mul_comm _ _)
    have hquarter:(1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ):=by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
      norm_num
    have hhalfReal:(1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ):=by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num
    have h4:(1/4:ℝ≥0∞)*4=1:=by
      rw [hquarter,show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4)]
      norm_num
    have hhalf:(4:ℝ≥0∞)*(1/2)=2:=by
      rw [hhalfReal,show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      norm_num
    have h32:(1/4:ℝ≥0∞)*32=8:=by
      rw [hquarter,show (32:ℝ≥0∞)=ENNReal.ofReal 32 by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4)]
      norm_num
    have h16:(32:ℝ≥0∞)*(1/2)=16:=by
      rw [hhalfReal,show (32:ℝ≥0∞)=ENNReal.ofReal 32 by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤32)]
      norm_num
    constructor
    · calc
        _≤b*g+(1/4:ℝ≥0∞)*(4*b*g):=add_le_add (mul_le_mul_left' ih.1 b) (mul_le_mul_left' ih.2.1 _)
        _=b*g+((1/4:ℝ≥0∞)*4)*b*g:=by ring
        _=4*b*(g*(1/2:ℝ≥0∞)):=by
          rw [h4,one_mul,show 4*b*(g*(1/2:ℝ≥0∞))=(4*(1/2:ℝ≥0∞))*b*g by ring,hhalf]
          ring
    · calc
        _≤c*g+2*(b*(4*b*g))+(1/4:ℝ≥0∞)*((4*c+32*b^2)*g):=
          add_le_add (add_le_add (mul_le_mul_left' ih.1 c) (mul_le_mul_left' (mul_le_mul_left' ih.2.1 b) 2))
            (mul_le_mul_left' ih.2.2 _)
        _=c*g+2*(b*(4*b*g))+(((1/4:ℝ≥0∞)*4)*c+((1/4:ℝ≥0∞)*32)*b^2)*g:=by ring
        _=(4*c+32*b^2)*(g*(1/2:ℝ≥0∞)):=by
          rw [h4,h32,show (4*c+32*b^2)*(g*(1/2:ℝ≥0∞))=((4*(1/2:ℝ≥0∞))*c+(32*(1/2:ℝ≥0∞))*b^2)*g by ring,hhalf,h16]
          ring

#print axioms actualNativePathCommonJetPowBudget432
#print axioms actualNativeQuarterPathJetRecurrence432
end
end Step17Source.Occupied.Marked
