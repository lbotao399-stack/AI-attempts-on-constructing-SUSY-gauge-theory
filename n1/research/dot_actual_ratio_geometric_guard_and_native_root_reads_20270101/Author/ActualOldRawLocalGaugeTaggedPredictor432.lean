import ActualOldRawLocalGaugeFrame432
import ActualOldRawCanonicalSignedActualPredictorLikelihood432

/-! Same actual raw tag Q(U) transforms by the retained true
fine-center gauge on coarse sites. Both normalized success
and actual fallback use same original ordered connector law. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativePathEdit948
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P" => T.sites actualFirstIdentityChannel432
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(g:Site N.val→SU2)
local notation "U'" => actualOldLocalGaugeField432 g U


variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)
variable (hUnique:∀y:Site M.val,rawSiteOK432 G U' y→∀f:I→SU2,
      f(G.root y)=1→(∀h:I→SU2,totalCost (rawPair432 G U' y)
        (actualOldUniformReference432 FrameOrder) f≤totalCost (rawPair432 G U' y)
        (actualOldUniformReference432 FrameOrder) h)→f=rawRootedMin432 G U' y)

theorem actualOldRawGaugeRootSite432(y:Site M.val):
    G.site y (G.root y)=fineCenter step.L step.hL hNM y:=by
  change endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (P.lift P.r0))=_
  rw [P.rootLift]
  simp [canonicalRoute,axisRoute,endSigned]

theorem actualOldRawGaugeConnector432(e:Link M.val)(k:TagB):
    rawConnector432 G U' a e k=
      actualOldRawConnectorMove432
        (g(fineCenter step.L step.hL hNM e.1))
        (g(fineCenter step.L step.hL hNM (advance e.1 e.2))) false
        (rawConnector432 G U a e k):=by
  apply actualOldRawConnectorForwardPhysical432 G G U U' a a e e (Equiv.refl TagB)
    (g(fineCenter step.L step.hL hNM e.1))
    (g(fineCenter step.L step.hL hNM (advance e.1 e.2)))
    (fun k=>g(G.site e.1 (G.sampleLeft e k)))
    (fun k=>g(G.site (advance e.1 e.2) (G.sampleRight e k)))
  · intro l
    simpa [actualOldRawGaugeRootSite432 T axialDecode member decode δF δQ Cn] using
      actualOldRawSelectedFrameGauge432 T axialDecode member decode δF δQ Cn U g
        e.1 a (G.sampleLeft e l) (hUnique e.1)
  · intro l
    simpa [actualOldRawGaugeRootSite432 T axialDecode member decode δF δQ Cn] using
      actualOldRawSelectedFrameGauge432 T axialDecode member decode δF δQ Cn U g
        (advance e.1 e.2) a (G.sampleRight e l) (hUnique (advance e.1 e.2))
  · intro l
    simp only [Equiv.refl_apply]
    rw [actualOldLocalGaugeTransport432]
    change _*_* (g(endSigned (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (P.lift (member e l)))) (List.replicate step.L (.inl e.2))))⁻¹=_
    rw [actualOldRawSharedLiftConnectorEndpoint432 T e (member e l)]

theorem actualOldRawGaugeTaggedPredictor432:
    rawPredictor432 G U' a b hδ=
      actualOldLocalGaugeField432 (fun y=>g(fineCenter step.L step.hL hNM y))
        (rawPredictor432 G U a b hδ):=by
  funext e
  have he:=actualOldRawSelectedBondMove432 G G U U' a a b b e e (Equiv.refl TagB)
    (g(fineCenter step.L step.hL hNM e.1))
    (g(fineCenter step.L step.hL hNM (advance e.1 e.2))) false
    (actualOldRawGaugeConnector432 T axialDecode member decode δF δQ Cn U g a hUnique e)
    (fun _=>rfl) hδ hδ rfl rfl
  simpa [rawPredictor432,actualOldLocalGaugeField432,actualOldRawConnectorMove432] using he

end
end Step17Source.Occupied.Marked
