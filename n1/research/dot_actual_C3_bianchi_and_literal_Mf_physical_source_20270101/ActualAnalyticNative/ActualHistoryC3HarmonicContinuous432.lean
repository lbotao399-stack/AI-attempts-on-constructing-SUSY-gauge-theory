import ActualHistoryC3HermitianReal432
import ActualHistoryBianchiMatrixLift432
import Mathlib.Topology.Algebra.Star

/-! Actual C3 harmonic continuity: every physical coordinate
involution and signed permutation fixes p=0. The exact signed
inverse is its analytic transpose at -p, never a freely chosen
inverse. Native continuity of actual B follows from joint analytic
division. -/
set_option maxHeartbeats 1800000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Filter
open scoped Matrix BigOperators Topology

theorem actualHistSignedMomentumContinuous432 (σ:HistSignedCoord):
    Continuous (histSignedMomentum σ):=by
  unfold histSignedMomentum
  fun_prop

theorem actualHistSignedMomentumZero432 (σ:HistSignedCoord):histSignedMomentum σ 0=0:=by
  funext i
  simp [histSignedMomentum]

theorem actualHistCohomologicalActionContinuous432 (r:ℕ)(σ:HistSignedCoord):
    Continuous (histCohomologicalAction r σ):=by
  apply continuous_pi
  intro I
  apply continuous_pi
  intro J
  unfold histCohomologicalAction
  by_cases h:I.val=J.val.image σ.1
  · simp only [h,if_true]
    unfold histFaceSignedPhase
    apply Continuous.const_mul
    apply Complex.continuous_exp.comp
    apply Continuous.const_mul
    apply continuous_finset_sum
    intro i _
    by_cases hi:σ.2 i <;> simp only [hi,if_true,if_false,Bool.false_eq_true] <;> fun_prop
  · simp only [h,if_false]
    exact continuous_const

theorem actualHistCohomologicalInverseContinuous432 (r:ℕ)(σ:HistSignedCoord):
    Continuous (fun p=>(histCohomologicalAction r σ p)⁻¹):=by
  simp_rw [actualHistCohomologicalInverse432]
  have h:Continuous (fun p=>histCohomologicalAction r σ (-p)):=
    (actualHistCohomologicalActionContinuous432 r σ).comp continuous_neg
  apply continuous_pi
  intro I
  apply continuous_pi
  intro J
  exact (continuous_apply I).comp ((continuous_apply J).comp h)

theorem actualHistC3HarmonicContinuous432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(γ:ℝ)
    (hB:ContinuousAt (histDoubleBianchiLift F) 0):
    ContinuousAt (actualC3FromDefect F γ) 0:=by
  let B:=histDoubleBianchiLift F
  let R:=histOrdinaryRealSym B
  let H:=histHermitianSym R
  have hrev:Continuous (fun p:HistMomentum=>fun i=>-star (p i)):=by
    fun_prop
  have hrevzero:(fun i:Fin 4=>-star ((0:HistMomentum) i))=(0:HistMomentum):=by funext i; simp
  have hB0:ContinuousAt B 0:=hB
  have hBR:ContinuousAt (fun p:HistMomentum=>B (fun i=>-star (p i))) 0:=by
    exact hB0.comp_of_eq hrev.continuousAt hrevzero
  have hBRmap:ContinuousAt (fun p:HistMomentum=>(B (fun i=>-star (p i))).map star) 0:=by
    apply continuousAt_pi.mpr
    intro I
    apply continuousAt_pi.mpr
    intro J
    exact (continuousAt_pi.mp ((continuousAt_pi.mp hBR) I) J).star
  have hR:ContinuousAt R 0:=by
    unfold R histOrdinaryRealSym
    exact (hB0.add hBRmap).const_smul (1/2:ℂ)
  have hRn:ContinuousAt (fun p:HistMomentum=>R (-p)) 0:=
    hR.comp_of_eq continuous_neg.continuousAt (neg_zero : -(0:HistMomentum)=0)
  have hRnt:ContinuousAt (fun p:HistMomentum=>(R (-p))ᵀ) 0:=by
    apply continuousAt_pi.mpr
    intro I
    apply continuousAt_pi.mpr
    intro J
    exact continuousAt_pi.mp (continuousAt_pi.mp hRn J) I
  have hH:ContinuousAt H 0:=by
    unfold H histHermitianSym
    exact (hR.add hRnt).const_smul (1/2:ℂ)
  have hS (σ:HistSignedCoord):ContinuousAt (fun p:HistMomentum=>
        (histCohomologicalAction 3 σ p)⁻¹*H (histSignedMomentum σ p)*
          histCohomologicalAction 3 σ p) 0:=by
    have hleft:ContinuousAt (fun p:HistMomentum=>(histCohomologicalAction 3 σ p)⁻¹) 0:=
      (actualHistCohomologicalInverseContinuous432 3 σ).continuousAt
    have hright:ContinuousAt (histCohomologicalAction 3 σ) 0:=
      (actualHistCohomologicalActionContinuous432 3 σ).continuousAt
    have hb:=hH.comp_of_eq (actualHistSignedMomentumContinuous432 σ).continuousAt
      (actualHistSignedMomentumZero432 σ)
    exact (hleft.mul hb).mul hright
  have hSall:ContinuousAt (fun p:HistMomentum=>histSignedSymmetricAverage 3 H p) 0:=by
    unfold histSignedSymmetricAverage
    have ha:ContinuousAt (fun p:HistMomentum=>∑σ:HistSignedCoord,
      (histCohomologicalAction 3 σ p)⁻¹*H (histSignedMomentum σ p)*
          histCohomologicalAction 3 σ p) 0:=by
      exact tendsto_finsetSum _ (fun σ _=>hS σ)
    exact ha.const_smul (1/384:ℂ)
  have he:Continuous (histDnext 3):=by
    apply continuous_pi
    intro I
    apply continuous_pi
    intro J
    unfold histDnext
    apply continuous_finsetSum
    intro a _
    by_cases h:I.val.erase a=J.val
    · simp only [h,if_true]
      unfold histQ
      fun_prop
    · simp only [h,if_false]
      exact continuous_const
  have het:Continuous (histDnextStar 3):=by
    unfold histDnextStar
    have hn:Continuous (fun p:HistMomentum=>histDnext 3 (-p)):=he.comp continuous_neg
    apply continuous_pi
    intro I
    apply continuous_pi
    intro J
    exact (continuous_apply I).comp ((continuous_apply J).comp hn)
  change ContinuousAt (fun p:HistMomentum=>histSignedSymmetricAverage 3 H p+
    (γ:ℂ) • (histDnextStar 3 p*histDnext 3 p)) 0
  exact hSall.add ((het.matrix_mul he).continuousAt.const_smul (γ:ℂ))

theorem actualHistC3HarmonicContinuousFromActualDefect432
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)(h0:(0:HistMomentum)∈D)
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(γ:ℝ)
    (hF:∀I J,AnalyticOnNhd ℂ (fun p=>F p I J) D)
    (hl:∀p∈D,histD1star p*F p=0)(hr:∀p∈D,F p*histD1 p=0):
    ContinuousAt (actualC3FromDefect F γ) 0:=by
  apply actualHistC3HarmonicContinuous432
  have h:∀I J,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I J) D:=
    (actualHistDoubleBianchiMatrix432 D hDom F hF hl hr).1
  apply continuousAt_pi.mpr
  intro I
  apply continuousAt_pi.mpr
  intro J
  exact (h I J 0 h0).continuousAt
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3HarmonicContinuousFromActualDefect432
