import ActualNativeEndpointGaugeDifferenceBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {I J Read:Type}

/-- Same actual labels, coefficients, lifts and reads; strengthen only
the physical path weight. The input budget must be established on this
exact stronger occurrence bank. -/
def actualNativeStrengthenedWeight432(A:ActualCountableColorPath I J Read)
    (len:∀i j,A.Path i j→ℝ)(ν:ℝ):ActualCountableColorPath I J Read where
  Path:=A.Path
  coeff:=A.coeff
  lift:=A.lift
  reads:=A.reads
  weight i j p:=A.weight i j p*Real.exp (ν*len i j p)
  weight_nonneg i j p:=mul_nonneg (A.weight_nonneg i j p) (Real.exp_pos _).le

theorem actualNativeShortLongPoint432(w l D ν ε e0 e1 f:ℝ)
    (hw:0≤w)(he0:0≤e0)(he1:0≤e1)(hν:0≤ν)(hε:0≤ε)
    (hs:l≤D→f≤ε*e1)(hl:D<l→f≤e0):
    w*f≤ε*(w*e1)+Real.exp (-ν*D)*(w*Real.exp (ν*l)*e0):=by
  by_cases h:l≤D
  · have h1:=mul_le_mul_of_nonneg_left (hs h) hw
    have h2:0≤Real.exp (-ν*D)*(w*Real.exp (ν*l)*e0):=by positivity
    calc
      _≤w*(ε*e1):=h1
      _=ε*(w*e1):=by ring
      _≤_:=le_add_of_nonneg_right h2
  · have hl':D<l:=lt_of_not_ge h
    have he: (1:ℝ)≤Real.exp (-ν*D)*Real.exp (ν*l):=by
      rw [←Real.exp_add,←Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hν (sub_nonneg.mpr hl'.le)]
    have h1:=mul_le_mul_of_nonneg_left (hl hl') hw
    have h2:0≤w*e0:=mul_nonneg hw he0
    have h3:0≤ε*(w*e1):=mul_nonneg hε (mul_nonneg hw he1)
    calc
      _≤w*e0:=h1
      _≤(Real.exp (-ν*D)*Real.exp (ν*l))*(w*e0):=by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right he h2
      _=Real.exp (-ν*D)*(w*Real.exp (ν*l)*e0):=by ring
      _≤_:=le_add_of_nonneg_left h3

/-- Interior labels are paid by actual common linear prices. Exterior
labels are paid by the same positive occurrence bank with a stronger
exponential physical weight. No supremum across field-dependent rows,
no fitted truncation, and no deletion of countable labels. -/
theorem actualNativeShortLongBudget432(A:ActualCountableColorPath I J Read)
    (len:∀i j,A.Path i j→ℝ)(D ν ε:ℝ)(hν:0≤ν)(hε:0≤ε)
    (P:ActualNativeCommonPathJetEnvelope432 A)(f:∀i j,A.Path i j→ActualColorBlock)
    (B C:ℝ≥0∞)
    (hB:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) B)
    (hC:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (actualNativeStrengthenedWeight432 A len ν) P.e0) C)
    (hshort:∀i j p c d,len i j p≤D→‖f i j p c d‖≤ε*P.e1 i j p c d)
    (hlong:∀i j p c d,D<len i j p→‖f i j p c d‖≤P.e0 i j p c d):
    ActualNativePathBudget432 (actualNativePathWithCoeff432 A f) (ENNReal.ofReal ε*B+ENNReal.ofReal (Real.exp (-ν*D))*C):=by
  let Q:=actualNativeStrengthenedWeight432 A len ν
  let L:=actualNativePathEnvelopePriceBank432 A P.e1
  let H:=actualNativePathEnvelopePriceBank432 Q P.e0
  let t:=ENNReal.ofReal (Real.exp (-ν*D))
  have hEntry(i:I×Fin 3)(j:J×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathWithCoeff432 A f) i j≤
      ENNReal.ofReal ε*actualOldNativeColorPathMatrixPrice432 L i j+t*actualOldNativeColorPathMatrixPrice432 H i j:=by
    rcases i with ⟨i,c⟩;rcases j with ⟨j,d⟩
    unfold actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
    dsimp [L,H,Q,t,actualNativePathEnvelopePriceBank432,actualNativePathWithCoeff432,actualNativeEnvelopeComplex432,actualNativeStrengthenedWeight432]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.pos0 _ _ _ _ _),abs_of_nonneg (P.pos1 _ _ _ _ _)]
    rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left,←ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro p
    rw [←ENNReal.ofReal_mul hε,←ENNReal.ofReal_mul (Real.exp_pos _).le,
      ←ENNReal.ofReal_add (mul_nonneg hε (mul_nonneg (A.weight_nonneg i j p) (P.pos1 i j p c d))) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (A.weight_nonneg i j p) (Real.exp_pos _).le) (P.pos0 i j p c d)))]
    apply ENNReal.ofReal_le_ofReal
    exact actualNativeShortLongPoint432 (A.weight i j p) (len i j p) D ν ε
      (P.e0 i j p c d) (P.e1 i j p c d) ‖f i j p c d‖ (A.weight_nonneg i j p)
      (P.pos0 i j p c d) (P.pos1 i j p c d) hν hε (hshort i j p c d) (hlong i j p c d)
  constructor
  · intro i
    unfold actualOldNativeColorPathRowPrice432
    calc
      _≤∑'j:J×Fin 3,(ENNReal.ofReal ε*actualOldNativeColorPathMatrixPrice432 L i j+t*actualOldNativeColorPathMatrixPrice432 H i j):=ENNReal.tsum_le_tsum (fun j=>hEntry i j)
      _=ENNReal.ofReal ε*actualOldNativeColorPathRowPrice432 L i+t*actualOldNativeColorPathRowPrice432 H i:=by
        rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left];rfl
      _≤_:=add_le_add (mul_le_mul_left' (hB.1 i) _) (mul_le_mul_left' (hC.1 i) _)
  · intro j
    unfold actualOldNativeColorPathColPrice432
    calc
      _≤∑'i:I×Fin 3,(ENNReal.ofReal ε*actualOldNativeColorPathMatrixPrice432 L i j+t*actualOldNativeColorPathMatrixPrice432 H i j):=ENNReal.tsum_le_tsum (fun i=>hEntry i j)
      _=ENNReal.ofReal ε*actualOldNativeColorPathColPrice432 L j+t*actualOldNativeColorPathColPrice432 H j:=by
        rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left];rfl
      _≤_:=add_le_add (mul_le_mul_left' (hB.2 j) _) (mul_le_mul_left' (hC.2 j) _)
#print axioms actualNativeShortLongBudget432
end
end Step17Source.Occupied.Marked
