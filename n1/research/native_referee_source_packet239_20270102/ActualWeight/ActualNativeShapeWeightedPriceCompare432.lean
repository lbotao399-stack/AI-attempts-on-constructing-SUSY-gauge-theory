import ActualNativeGaugeMassBudget432
import ActualOldNativeFixedCountableShape432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {I J Read:Type}

/-- Same complete original occurrence transported by the literal shape;
price comparison is made on weighted positive entries before any sum. -/
theorem actualNativeShapeWeightedPriceCompare432(A B:ActualCountableColorPath I J Read)
    (h:∀i j,A.Path i j≃B.Path i j)
    (f:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)
    (g:∀i j,B.Path i j→ActualNativeRealColorEnvelope432)
    (hf:∀i j p c d,0≤f i j p c d)(hg:∀i j p c d,0≤g i j p c d)
    (c:ℝ)(hc:0≤c)(b:ℝ≥0∞)
    (hb:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 B g) b)
    (hpg:∀i j p u v,A.weight i j p*f i j p u v≤c*(B.weight i j (h i j p)*g i j (h i j p) u v)):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A f) (ENNReal.ofReal c*b):=by
  have hEntry(u:I×Fin 3)(v:J×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A f) u v≤
      ENNReal.ofReal c*actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 B g) u v:=by
    rcases u with ⟨i,u⟩;rcases v with ⟨j,v⟩
    unfold actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
      actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf _ _ _ _ _),abs_of_nonneg (hg _ _ _ _ _)]
    rw [←ENNReal.tsum_mul_left,←(h i j).tsum_eq]
    apply ENNReal.tsum_le_tsum
    intro p
    rw [←ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hpg i j p u v)
  constructor
  · intro i
    unfold actualOldNativeColorPathRowPrice432
    calc
      _≤∑'j:J×Fin 3,ENNReal.ofReal c*actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 B g) i j:=ENNReal.tsum_le_tsum (hEntry i)
      _=ENNReal.ofReal c*actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 B g) i:=ENNReal.tsum_mul_left
      _≤_:=mul_le_mul_left' (hb.1 i) _
  · intro j
    unfold actualOldNativeColorPathColPrice432
    calc
      _≤∑'i:I×Fin 3,ENNReal.ofReal c*actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 B g) i j:=ENNReal.tsum_le_tsum (fun i=>hEntry i j)
      _=ENNReal.ofReal c*actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 B g) j:=ENNReal.tsum_mul_left
      _≤_:=mul_le_mul_left' (hb.2 j) _

/-- Exact polynomial cost of the canonical compensating route paid by
an additional positive exponential length margin. -/
theorem actualNativeSquaredLengthExponentialReserve432(δ l:ℝ)(hδ:0<δ)(hl:0≤l):
    (1+l)^2≤(1+2/δ)^2*Real.exp (δ*l):=by
  have hhalf:0≤δ*l/2:=by positivity
  have h1:1+δ*l/2≤Real.exp (δ*l/2):=by linarith [Real.add_one_le_exp (δ*l/2)]
  have h2:1+l≤(1+2/δ)*(1+δ*l/2):=by
    have hcancel:(2/δ)*(δ*l/2)=l:=by field_simp <;> ring
    nlinarith [show 0≤2/δ by positivity,hhalf,hcancel]
  have h3:1+l≤(1+2/δ)*Real.exp (δ*l/2):=h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  calc
    _≤((1+2/δ)*Real.exp (δ*l/2))^2:=pow_le_pow_left₀ (by positivity) h3 2
    _=(1+2/δ)^2*Real.exp (δ*l):=by rw [mul_pow,←Real.exp_nat_mul];congr 2;ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeShapeWeightedPriceCompare432
#print axioms Step17Source.Occupied.Marked.actualNativeSquaredLengthExponentialReserve432
