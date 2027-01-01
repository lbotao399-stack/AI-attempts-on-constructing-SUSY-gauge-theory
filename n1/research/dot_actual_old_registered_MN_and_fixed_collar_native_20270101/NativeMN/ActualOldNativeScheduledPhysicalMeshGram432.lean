import ActualOldAdmittedPhysicalMeshGramBank432
import ActualOldNativeC3ScheduledPositive432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open MeasureTheory
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeScheduledPhysicalMeshGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (a:HistAlias M.val):
    ActualOldCorrectedMeshSymbolGramInputs432 steps step
      (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) (actualOldMeshP432 a):=by
  let K:=step.J
  let σ:=actualOldNativeC3StageSigma432 J κmin D
  let σ':=actualOldNativeC3StageSigma432 K κmin D
  let γ:=actualOldNativeC3ScheduledGamma432 J K κmin D
  let C:=actualOldNativeC3ScheduledRootBounds432 J K κmin D
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let S:=actualOldDiagonalHistory432 steps
  let p:=actualOldMeshP432 a
  have hp:=actualOldMeshPFundamental432 a
  have hPos:=actualOldNativeC3ScheduledPositive432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock p hp
  have hH:(actualOrdinaryC3 S step row p).IsHermitian:=
    actualHistC3HermitianReal432 (actualOrdinaryFstar S step row) row.γ3 p (fun i=>(hp i).1)
  have hσ:0≤σ:=(actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hσ':0≤σ':=(actualOldNativeC3StageSigmaPositive432 K κmin D).le
  have hw:0<actualOldNativeFstarUniformWidth432 J K κmin σ σ':=
    (actualOldNativeFstarUniformDoubleBianchi432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ
      hmin hκ hκs hσ hσ' C).1
  have hpW:p∈actualHistoryComplexBox432 (actualOldNativeFstarUniformWidth432 J K κmin σ σ'):=
    fun i=>⟨(hp i).2.trans_lt (by linarith),by rw [show (p i).im=0 from (hp i).1,abs_zero]; exact hw⟩
  have hFactor:histDnextStar 2 p*actualOrdinaryC3 S step row p*histDnext 2 p=actualOrdinaryFstar S step row p:=
    actualOldNativeC3UniformLiteralFactor432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ hmin hκ hκs hσ hσ' C p hpW
  exact actualOldAdmittedPhysicalMeshGramBank432 J steps step hA hOdd hL hK hJK hKJ
    κmin σ σ' γ hmin hκ hκs hσ hσ' C a
    ⟨hH,hPos.1,hPos.2.1,hPos.2.2.1,hFactor⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledPhysicalMeshGram432
