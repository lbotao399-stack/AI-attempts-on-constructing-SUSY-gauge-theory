import ActualNativeLocalSeriesDerivativePrice432
import ActualNativeCommonFieldJetClosure432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal Topology
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

theorem actualNativeCommonEnvelopeEntryUnweightedLe432
    (A:ActualCountableColorPath I J Read)(b:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)
    (hb:∀i j p c d,0≤b i j p c d)(hW:∀i j p,1≤A.weight i j p)
    (i:I)(j:J)(c d:Fin 3)(hs:Summable (fun p:A.Path i j=>b i j p c d)):
    ENNReal.ofReal (∑'p:A.Path i j,b i j p c d)≤
      actualOldNativeColorPathEntryPrice432 (actualNativePathEnvelopePriceBank432 A b) i j c d:=by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun p=>hb i j p c d) hs]
  unfold actualOldNativeColorPathEntryPrice432 actualNativePathEnvelopePriceBank432
    actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _ _ _ _ _)]
  apply ENNReal.tsum_le_tsum
  intro p
  apply ENNReal.ofReal_le_ofReal
  exact le_mul_of_one_le_left (hb i j p c d) (hW i j p)

/-- Numerical Fréchet prices of the complete signed evaluated entry,
using the same physical positive path envelopes. The second derivative
factor 2 is the genuine real polarization constant, not a fitted cap. -/
theorem actualNativeCommonPathEntryDerivativePrice432
    (A:ActualCountableColorPath I J Read)(F:ActualNativePathField432 A X)
    (E:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)(hs:IsOpen s)(hc:IsPreconnected s)
    (x₀:X)(hx₀:x₀∈s)(hF:ActualNativeCommonFieldJetBound432 A F E s)
    (hW:∀i j p,1≤A.weight i j p)
    (B0 B1 B2:ℝ≥0∞)(hf0:B0≠⊤)(hf1:B1≠⊤)(hf2:B2≠⊤)
    (hP0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e0) B0)
    (hP1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e1) B1)
    (hP2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e2) B2)
    (i:I)(j:J)(c d:Fin 3)(x:X)(hx:x∈s):
    let f:=fun y:X=>∑'p:A.Path i j,F i j p y c d
    ENNReal.ofReal ‖f x‖≤actualOldNativeColorPathEntryPrice432 (actualNativePathEnvelopePriceBank432 A E.e0) i j c d ∧
    ENNReal.ofReal ‖fderiv ℝ f x‖≤actualOldNativeColorPathEntryPrice432 (actualNativePathEnvelopePriceBank432 A E.e1) i j c d ∧
    ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ f) x‖≤2*actualOldNativeColorPathEntryPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) i j c d:=by
  let f:=fun y:X=>∑'p:A.Path i j,F i j p y c d
  have hb0:=actualNativePathCommonEntrySummable432 A E.e0 E.pos0 hW B0 hf0 hP0 i j c d
  have hb1:=actualNativePathCommonEntrySummable432 A E.e1 E.pos1 hW B1 hf1 hP1 i j c d
  have hb2:=actualNativePathCommonEntrySummable432 A E.e2 E.pos2 hW B2 hf2 hP2 i j c d
  have hp(p:A.Path i j)(y:X)(hy:y∈s):
      ‖fderiv ℝ (fun y=>F i j p y c d) y‖≤E.e1 i j p c d ∧
      ‖fderiv ℝ (fderiv ℝ (fun y=>F i j p y c d)) y‖≤2*E.e2 i j p c d:=
    actualNativeLocalLineToFDerivPrice432 (fun y=>F i j p y c d) y
      (hF.smooth i j p c d).contDiffAt (E.e1 i j p c d) (E.e2 i j p c d)
      (E.pos1 i j p c d) (E.pos2 i j p c d) (hF.first i j p c d y hy) (hF.second i j p c d y hy)
  have h:=actualNativeLocalSeriesDerivativePrice432 (fun p y=>F i j p y c d) s hs hc x₀ hx₀
    _ _ _ hb0 hb1 (hb2.mul_left 2) (fun p=>hF.smooth i j p c d) (hF.value i j · c d)
    (fun p y hy=>(hp p y hy).1) (fun p y hy=>(hp p y hy).2) x hx
  refine ⟨(ENNReal.ofReal_le_ofReal h.2.2.1).trans (actualNativeCommonEnvelopeEntryUnweightedLe432 A E.e0 E.pos0 hW i j c d hb0),
    (ENNReal.ofReal_le_ofReal h.2.2.2.1).trans (actualNativeCommonEnvelopeEntryUnweightedLe432 A E.e1 E.pos1 hW i j c d hb1),?_⟩
  calc
    _≤ENNReal.ofReal (∑'p:A.Path i j,2*E.e2 i j p c d):=ENNReal.ofReal_le_ofReal h.2.2.2.2
    _=2*ENNReal.ofReal (∑'p:A.Path i j,E.e2 i j p c d):=by rw [tsum_mul_left,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)];norm_num
    _≤_:=mul_le_mul_left' (actualNativeCommonEnvelopeEntryUnweightedLe432 A E.e2 E.pos2 hW i j c d hb2) _
#print axioms actualNativeCommonEnvelopeEntryUnweightedLe432
#print axioms actualNativeCommonPathEntryDerivativePrice432
end
end Step17Source.Occupied.Marked
