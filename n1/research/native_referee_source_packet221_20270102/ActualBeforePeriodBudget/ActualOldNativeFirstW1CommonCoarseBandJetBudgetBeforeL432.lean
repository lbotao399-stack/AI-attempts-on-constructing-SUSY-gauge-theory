import ActualOldNativeBandCommonJetAdapter432
import ActualOldNativeBandCommonBudgetBridge432
import ActualOldNativeCommonQuarterFromUniformMoment432
import ActualNativePathCommonJetSeries432
import ActualOldNativeBandErrorCommonEnvelopeCompleteRows432
import ActualOldNativeBandTransportCommonEnvelopeCompleteRows432
import ActualOldNativeBandFourierMomentUniform432
import ActualOldNativeFirstW1BandFourierUniform432
import ActualOldNativeDirectFrameJetCap432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
theorem actualOldNativeFirstW1CommonCoarseBandJetBudgetBeforeL432:
    ∃(w B C:ℝ),∃hw:0<w,∃hB:0<B,∃hC:0<C,∃Budget:ℝ≥0∞,Budget<∞∧
      (∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤1→‖u‖≤1→
        ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
        ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C) ∧
      ∀K:ℝ,∀hK:0<K,∃η:ℝ,∃hη:0<η,
      ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀a:ℝ,0≤a→2*a*L≤w/2→
      ∀{n:ℕ}[NeZero n]{Read:Type}(cut:NativeSite n)(rm:Link n→List Read),
      let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
      let H:=actualOldNativeBandTransport432 F (fun _=>1) cut rm L a
      let E:=actualOldNativeBandError432 F (fun _=>1) cut η K rm L a
      let h:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm L a
      let e:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm L a
      ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H h.e0) Budget ∧
        ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H h.e1) Budget ∧
        ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H h.e2) Budget ∧
        ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E e.e0) (1/4) ∧
        ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E e.e1) Budget ∧
        ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E e.e2) Budget:=by
  obtain ⟨w,KF,hw,hKF,hF⟩:=actualOldNativeFirstW1BandFourierUniform432
  obtain ⟨M,hM,hMoment⟩:=actualOldNativeBandFourierMomentUniform432 w KF hKF.le hw
  obtain ⟨B,C,hB,hC,hFrame⟩:=actualOldNativeDirectFrameJetCap432 1
  let Kprice:=8*(B+C+B^2)
  have hKp:0<Kprice:=by dsimp [Kprice];positivity
  let BH0:=ENNReal.ofReal (3/24:ℝ)*M
  let BH12:=ENNReal.ofReal (3*Kprice/24)*M
  let BE12:=ENNReal.ofReal (48*(2*Kprice/(24:ℝ)^2))*M^2
  have hBH0:BH0<∞:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM
  have hBH12:BH12<∞:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM
  have hBE12:BE12<∞:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa only [pow_two] using ENNReal.mul_lt_top hM hM)
  let Budget:=BH0+BH12+BE12
  refine ⟨w,B,C,hw,hB,hC,Budget,ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hBH0,hBH12⟩,hBE12⟩,hFrame,?_⟩
  intro K hK
  obtain ⟨η,hη,hquarter⟩:=actualOldNativeCommonQuarterFromUniformMoment432 M hM K hK
  refine ⟨η,hη,?_⟩
  intro L hL ho h3 a ha hsmall
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  have hF':∀z s t,‖F z s t‖≤KF*Real.exp (-w*(actualOldNativeBandLiftLength432 z:ℝ)):=fun z s t=>(hF L hL ho h3 z s t).2
  let P:=∑'p:ActualOldNativeBandPath432,ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F L a p)
  have hP:P≤M:=hMoment F L a ha hsmall hF'
  have hPfin:P<∞:=hP.trans_lt hM
  have hP2:P^2≤M^2:=pow_le_pow_left' hP 2
  have hsmallE':ENNReal.ofReal η*(ENNReal.ofReal (48*(2*K/(24:ℝ)^2))*P^2)≤1/4:=hquarter P hP
  intro n hn Read cut rm
  let H:=actualOldNativeBandTransport432 F (fun _=>1) cut rm L a
  let E:=actualOldNativeBandError432 F (fun _=>1) cut η K rm L a
  let h:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm L a
  let e:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm L a
  have bH0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H h.e0) Budget:=by
    change ActualNativePathBudget432 (actualOldNativeBandTransportCommonEnvelope432 F cut 1 (by norm_num) rm L a).bank Budget
    refine actualNativePathBudgetMono432 _ _ _ (actualOldNativeBandTransportCommonBudget432 F cut 1 (by norm_num) rm L a) ?_
    simp only [mul_one]
    exact (mul_le_mul_left' hP _).trans (by dsimp [Budget,BH0];exact le_self_add.trans le_self_add)
  have bH12:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H h.e1) Budget:=by
    change ActualNativePathBudget432 (actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hKp.le rm L a).bank Budget
    refine actualNativePathBudgetMono432 _ _ _ (actualOldNativeBandTransportCommonBudget432 F cut Kprice hKp.le rm L a) ?_
    exact (mul_le_mul_left' hP _).trans (by dsimp [Budget,BH12];exact le_add_self.trans le_self_add)
  have bE0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E e.e0) (1/4):=by
    change ActualNativePathBudget432 (actualOldNativeBandErrorCommonEnvelope432 F cut η K η K hη hK rm L a).bank (1/4)
    exact actualNativePathBudgetMono432 _ _ _
      (actualOldNativeBandErrorCommonBudget432 F cut η K η K hη hK rm L a ha) hsmallE'
  have bE12:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E e.e1) Budget:=by
    change ActualNativePathBudget432 (actualOldNativeBandErrorCommonEnvelope432 F cut η K 1 Kprice (by norm_num) hKp rm L a).bank Budget
    refine actualNativePathBudgetMono432 _ _ _
      (actualOldNativeBandErrorCommonBudget432 F cut η K 1 Kprice (by norm_num) hKp rm L a ha) ?_
    exact ((by simpa only [ENNReal.ofReal_one,one_mul] using mul_le_mul_left' hP2 (ENNReal.ofReal (48*(2*Kprice/(24:ℝ)^2)))) : _≤BE12).trans (by exact le_add_self)
  exact ⟨bH0,bH12,bH12,bE0,bE12,bE12⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1CommonCoarseBandJetBudgetBeforeL432
