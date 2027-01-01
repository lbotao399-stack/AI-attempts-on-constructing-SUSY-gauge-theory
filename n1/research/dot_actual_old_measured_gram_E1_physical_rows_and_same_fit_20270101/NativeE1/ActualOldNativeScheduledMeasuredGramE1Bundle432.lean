import ActualOldNativeScheduledUncutPhysicalMNComplete432
import ActualOldNativeScheduledActualMeasuredE1Transfer432

/-! Same physical row, same original history and same original shared site
records: both exact uncut flat relations are supplied together. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
open MeasureTheory
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeScheduledMeasuredGramE1Bundle432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (A:Site N.val→Fin 4×Fin 3→ℝ)(B0:Site M.val→Fin 4×Fin 3→ℝ):
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let K0:=actualOldUncutFlatN432 (M:=M) steps step row
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    let e:InputRow (RegisteredFace N.val) (RegisteredBond M.val)→ℝ:=fun r=>match r with
      | .inl f=>actualOldNativeRealJCurvature432 S row.σfine row.cdfine row.fineRoot
        (actualOldNativeRealCurl432 A) f
      | .inr q=>Real.sqrt step.κ*(B0 q.1.1 (q.1.2,q.2)-
        ∑a:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1)
          (actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeFlatSharedSite432 T) step.hL hNM q.1) q.2 a*
          A a.1.1 (a.1.2,a.2))
    let E:=actualOldNativeRealJCurvature432 O row.σout row.cdout row.outRoot
      (actualOldNativeRealCurl432 B0)
    (L0.transpose*L0+K0.transpose*K0=1) ∧ L0.transpose *ᵥ e=E := by
  constructor
  · exact actualOldNativeScheduledUncutPhysicalMNComplete432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs D hD hDen hBlock hNM
  · exact actualOldNativeScheduledActualMeasuredE1Transfer432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs D hNM T A B0

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledMeasuredGramE1Bundle432
