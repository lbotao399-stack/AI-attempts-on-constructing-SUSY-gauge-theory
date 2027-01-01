import ActualOldNativeDoubleLiftEntryCap432
import ActualOldNativeFstarUniformEntryBound432

/-! The genuine original double Bianchi coefficient of the
actual corrected old Fstar is uniformly bounded on an explicitly
smaller common before-L box; all cap inputs actual except one
universal reciprocal denominator bound, proved independently. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open MeasureTheory Set

theorem actualOldNativeFstarUniformDoubleLiftCap432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w:ℝ)(hw:0<w)(hwu:w≤actualOldNativeFstarUniformWidth432 J step.J κmin σ σ')
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldNativeDoubleLiftWidth432 w))(I J':HistFace 3):
    ‖histDoubleBianchiLift (actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C)) p I J'‖≤
      actualOldNativeDoubleLiftCap432 w (actualOldNativeFstarUniformConstant432 J step.J κmin σ σ' w) D:=by
  let F:=actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
    (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C)
  let M:=actualOldNativeFstarUniformConstant432 J step.J κmin σ σ' w
  have hB:∀p∈actualHistoryComplexBox432 w,∀a b,‖F p a b‖≤M:=
    fun p hp a b=>actualOldNativeFstarUniformEntryBound432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu p hp a b
  have h0:(0:HistMomentum)∈actualHistoryComplexBox432 w:=by
    intro i;simp;exact ⟨by positivity,hw⟩
  let a:HistTwo:=⟨{0,1},by decide⟩
  have hM:0≤M:=(norm_nonneg _).trans (hB 0 h0 a a)
  have hAnal:∀I J,AnalyticOnNhd ℂ (fun p=>F p I J) (actualHistoryComplexBox432 w):=by
    intro I J' p hp
    have h:=actualOldNativeFstarUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu p hp
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp h) I)) J'
  have hwT:w≤actualOldNativeTUniformWidth432 J step.J κmin:=hwu.trans (min_le_left _ _)
  have hw1:w≤1/100:=hwT.trans (min_le_left _ _)
  exact actualOldNativeDoubleLiftEntryCap432 F w M D hw hw1 hM hD hDen hAnal hB p hp I J'

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarUniformDoubleLiftCap432
