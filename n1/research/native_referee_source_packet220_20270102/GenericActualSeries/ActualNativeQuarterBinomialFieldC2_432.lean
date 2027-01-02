import ActualNativePathCommonFieldOps432
import ActualNativeCommonPathSeriesC2Receiver432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal Topology
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
variable {I Read:Type}[DecidableEq I]

/-- Exact original complete binomial-labelled series of a physical
coarse error field. This is a genuine C² result on the same open
neighbourhood, with all numerical majorants common across v and
unit directions. No new path labels or fitted operators. -/
theorem actualNativeQuarterBinomialFieldC2_432
    (A:ActualCountableColorPath I I Read)(f:ActualNativePathField432 A X)
    (E:ActualNativeCommonPathJetEnvelope432 A)
    (s:Set X)(hs:IsOpen s)(hc:IsPreconnected s)(x0:X)(hx0:x0∈s)
    (hf:actualNativePathFieldC2_432 A f)
    (hW:∀i j p,1≤A.weight i j p)
    (b c:ℝ≥0∞)(hb:b≠⊤)(hc':c≠⊤)
    (hP0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e0) (1/4))
    (hP1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e1) b)
    (hP2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e2) c)
    (h0:∀i j p a d x,x∈s→‖f i j p x a d‖≤E.e0 i j p a d)
    (h1:∀i j p a d x,x∈s→∀u:X,‖u‖≤1→‖deriv (fun t:ℝ=>f i j p (x+t•u) a d) 0‖≤E.e1 i j p a d)
    (h2:∀i j p a d x,x∈s→∀u:X,‖u‖≤1→‖iteratedDeriv 2 (fun t:ℝ=>f i j p (x+t•u) a d) 0‖≤E.e2 i j p a d)
    (i j:I)(a d:Fin 3):
    let V:=ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 A.pow
    let F:=actualNativePathFieldSeries432 A.pow actualOldNativeBandBinomialCoefficient432
      (actualNativePathFieldPow432 A f)
    ContDiffOn ℝ 2 (fun x=>∑'p:V.Path i j,F i j p x a d) s:=by
  let V:=ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 A.pow
  let F:=actualNativePathFieldSeries432 A.pow actualOldNativeBandBinomialCoefficient432
    (actualNativePathFieldPow432 A f)
  let C:=actualNativePathSeriesCommonEnvelope432 A.pow actualOldNativeBandBinomialCoefficient432
    (actualNativePathPowCommonJetEnvelope432 A E)
  have hC:=actualNativeQuarterBinomialCommonJetBudget432 A E b c hP0 hP1 hP2
  have hWF:∀i j p,1≤V.weight i j p:=by
    intro i j p
    exact actualNativePathWeightPowOne432 A hW p.1 i j p.2
  have hFF:actualNativePathFieldC2_432 V F:=
    actualNativePathFieldSeriesC2_432 A.pow actualOldNativeBandBinomialCoefficient432
      (actualNativePathFieldPow432 A f) (actualNativePathFieldPowC2_432 A f hf)
  have hbound (x:X)(hx:x∈s)(u:X)(hu:‖u‖≤1)
      (i j:I)(p:V.Path i j)(a d:Fin 3):
      ‖F i j p x a d‖≤C.e0 i j p a d ∧
      ‖deriv (fun t:ℝ=>F i j p (x+t•u) a d) 0‖≤C.e1 i j p a d ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>F i j p (x+t•u) a d) 0‖≤C.e2 i j p a d:=by
    let g:=actualNativePathFieldLine432 A f x u
    have hg:actualNativePathLineC2_432 A g:=actualNativePathFieldLineC2_432 A f hf x u
    have hp:=actualNativePathCommonJetPowPointwise432 A g hg E 0
      (fun i j p a d=>by simpa [g,actualNativePathFieldLine432] using h0 i j p a d x hx)
      (fun i j p a d=>h1 i j p a d x hx u hu)
      (fun i j p a d=>h2 i j p a d x hx u hu)
    have hS:=actualNativePathCommonJetSeriesPointwise432 A.pow actualOldNativeBandBinomialCoefficient432
      (actualNativePathLinePow432 A g)
      (actualNativePathPowCommonJetEnvelope432 A E) 0
      (fun k i j p a d=>(hp k i j p a d).1)
      (fun k i j p a d=>(hp k i j p a d).2.1)
      (fun k i j p a d=>(hp k i j p a d).2.2) i j p a d
    have hline:actualNativePathFieldLine432 V F x u=
        actualNativePathLineSeries432 A.pow actualOldNativeBandBinomialCoefficient432
          (actualNativePathLinePow432 A g):=by
      dsimp only [V,F]
      rw [actualNativePathFieldSeriesLine432]
      apply congrArg (actualNativePathLineSeries432 A.pow actualOldNativeBandBinomialCoefficient432)
      funext k
      exact actualNativePathFieldPowLine432 A f x u k
    rw [←hline] at hS
    simpa only [actualNativePathFieldLine432,actualNativePathLineD1_432,actualNativePathLineD2_432,
      actualNativePathWithCoeff432,zero_smul,add_zero] using hS
  have hfin1:2*(4*b)≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hb)
  have hfin2:2*(4*c+32*b^2)≠⊤:=ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hc',
      ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hb)⟩)
  exact actualNativeCommonPathEntryC2Receiver432 V C F s hs hc x0 hx0 hFF hWF
    2 (2*(4*b)) (2*(4*c+32*b^2)) (by norm_num) hfin1 hfin2 hC.1 hC.2.1 hC.2.2
    (fun i j p a d x hx=>(hbound x hx 0 (by simp) i j p a d).1)
    (fun i j p a d x hx u hu=>(hbound x hx u hu i j p a d).2.1)
    (fun i j p a d x hx u hu=>(hbound x hx u hu i j p a d).2.2) i j a d

#print axioms actualNativeQuarterBinomialFieldC2_432
end
end Step17Source.Occupied.Marked
