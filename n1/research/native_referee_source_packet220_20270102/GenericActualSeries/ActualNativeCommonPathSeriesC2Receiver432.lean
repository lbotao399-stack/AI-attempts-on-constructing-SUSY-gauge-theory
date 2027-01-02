import ActualNativePathCommonJetEnvelope432
import ActualNativeLineHessianOperatorPrice432
import ActualOldNativeLocalC2Series432
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal Topology
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {I J Read:Type}

/-- A finite positive weighted countable price, with the actual
weight at least one, gives summable unweighted numerical coefficients. -/
theorem actualNativeWeightedRealSummable432{α:Type}(w B:α→ℝ)
    (hw:∀p,1≤w p)(hB:∀p,0≤B p)
    (hfinite:(∑'p,ENNReal.ofReal (w p*B p))≠⊤):Summable B:=by
  let b : α → NNReal := fun p=>⟨B p,hB p⟩
  change Summable (fun p=>(b p:ℝ))
  apply ENNReal.tsum_coe_ne_top_iff_summable_coe.mp
  apply ne_top_of_le_ne_top hfinite
  apply ENNReal.tsum_le_tsum
  intro p
  rw [show (b p:ℝ≥0∞)=ENNReal.ofReal (B p) by rw [ENNReal.ofReal_eq_coe_nnreal (hB p)]; rfl]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.mpr (hw p)) (hB p)])

theorem actualNativePathCommonEntrySummable432
    (A:ActualCountableColorPath I J Read)
    (b:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)
    (hb:∀i j p c d,0≤b i j p c d)
    (hW:∀i j p,1≤A.weight i j p)
    (B:ℝ≥0∞)(hB:B≠⊤)
    (hPrice:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A b) B)
    (i:I)(j:J)(c d:Fin 3):
    Summable (fun p:A.Path i j=>b i j p c d):=by
  have hentry:actualOldNativeColorPathEntryPrice432 (actualNativePathEnvelopePriceBank432 A b) i j c d≤B:=by
    refine (ENNReal.le_tsum (f:=fun q:J×Fin 3=>actualOldNativeColorPathMatrixPrice432
      (actualNativePathEnvelopePriceBank432 A b) (i,c) q) (j,d)).trans (hPrice.1 (i,c))
  unfold actualOldNativeColorPathEntryPrice432 actualNativePathEnvelopePriceBank432
    actualNativePathWithCoeff432 actualNativeEnvelopeComplex432 at hentry
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _ _ _ _ _)] at hentry
  exact actualNativeWeightedRealSummable432 (fun p=>A.weight i j p) (fun p=>b i j p c d)
    (hW i j) (fun p=>hb i j p c d) (ne_top_of_le_ne_top hB hentry)

/-- Use the same original labels and common independent-field numerical
envelope, not a field-dependent sum of directional derivatives.
One unit-direction bound gives the actual nested Fréchet norm at
each label; summability is then taken over those fixed positive prices. -/
theorem actualNativeCommonPathEntryC2Receiver432
    {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
    (A:ActualCountableColorPath I J Read)(E:ActualNativeCommonPathJetEnvelope432 A)
    (f:∀i j,A.Path i j→X→ActualColorBlock)
    (s:Set X)(hs:IsOpen s)(hc:IsPreconnected s)(x0:X)(hx0:x0∈s)
    (hF:∀i j p c d,ContDiff ℝ 2 (fun x=>f i j p x c d))
    (hW:∀i j p,1≤A.weight i j p)
    (B0 B1 B2:ℝ≥0∞)(hf0:B0≠⊤)(hf1:B1≠⊤)(hf2:B2≠⊤)
    (hP0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e0) B0)
    (hP1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e1) B1)
    (hP2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e2) B2)
    (h0:∀i j p c d x,x∈s→‖f i j p x c d‖≤E.e0 i j p c d)
    (h1:∀i j p c d x,x∈s→∀u:X,‖u‖≤1→‖deriv (fun t:ℝ=>f i j p (x+t•u) c d) 0‖≤E.e1 i j p c d)
    (h2:∀i j p c d x,x∈s→∀u:X,‖u‖≤1→‖iteratedDeriv 2 (fun t:ℝ=>f i j p (x+t•u) c d) 0‖≤E.e2 i j p c d)
    (i:I)(j:J)(c d:Fin 3):
    ContDiffOn ℝ 2 (fun x=>∑'p:A.Path i j,f i j p x c d) s:=by
  have hb0:=actualNativePathCommonEntrySummable432 A E.e0 E.pos0 hW B0 hf0 hP0 i j c d
  have hb1:=actualNativePathCommonEntrySummable432 A E.e1 E.pos1 hW B1 hf1 hP1 i j c d
  have hb2:=actualNativePathCommonEntrySummable432 A E.e2 E.pos2 hW B2 hf2 hP2 i j c d
  have hp(p:A.Path i j)(x:X)(hx:x∈s):
      ‖fderiv ℝ (fun x=>f i j p x c d) x‖≤E.e1 i j p c d ∧
      ‖fderiv ℝ (fderiv ℝ (fun x=>f i j p x c d)) x‖≤2*E.e2 i j p c d:=
    actualNativeLocalLineToFDerivPrice432 (fun x=>f i j p x c d) x
      (hF i j p c d).contDiffAt (E.e1 i j p c d) (E.e2 i j p c d)
      (E.pos1 i j p c d) (E.pos2 i j p c d) (h1 i j p c d x hx) (h2 i j p c d x hx)
  exact actualOldNativeLocalC2Series432 (fun p x=>f i j p x c d) s hs hc x0 hx0
    _ _ _ hb0 hb1 (hb2.mul_left 2) (fun p=>hF i j p c d) (h0 i j · c d)
    (fun p x hx=>(hp p x hx).1) (fun p x hx=>(hp p x hx).2)

#print axioms actualNativeWeightedRealSummable432
#print axioms actualNativePathCommonEntrySummable432
#print axioms actualNativeCommonPathEntryC2Receiver432
end
end Step17Source.Occupied.Marked
