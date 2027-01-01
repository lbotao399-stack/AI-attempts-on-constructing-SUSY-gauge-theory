import ActualOldNativeRawReverseLikelihoodGauge432
import ActualOldNativeRawReverseLikelihoodBorel432
import ActualOldNativeRawReverseLikelihoodKeys432
/-! Exact original native site/bond key reentry for the gauge-invariant
Borel relative likelihood, including arbitrary retained owner key sets.
Full native product is exactly the physical-key product by the existing
actual native-site equivalence, no new tags or duplicated sites. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851
open MeasureTheory
open scoped BigOperators
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(b:Link M.val→TagB)

theorem actualOldNativeRawReverseLikelihoodKeyGauge432(g:Site N.val→SU2)(U:Config N.val)
    (hδQ:δQ≤1)(hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (l:ActualOldNativeReverseLikelihoodKey432 M.val):
    actualOldNativeRawReverseLikelihoodKey432 G (actualOldLocalGaugeField432 g U) a b l=
      actualOldNativeRawReverseLikelihoodKey432 G U a b l:=by
  unfold actualOldNativeRawReverseLikelihoodKey432
  exact actualOldNativeRawReverseLikelihoodGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a b hδQ hδF hF _

theorem actualOldNativeRawReverseLikelihoodKeyBorel432(hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (l:ActualOldNativeReverseLikelihoodKey432 M.val):
    Measurable (fun U:Config N.val=>actualOldNativeRawReverseLikelihoodKey432 G U a b l):=by
  unfold actualOldNativeRawReverseLikelihoodKey432
  exact actualOldNativeRawReverseLikelihoodBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδF hF _

theorem actualOldNativeRawReverseLikelihoodKeyOwnerGauge432(g:Site N.val→SU2)(U:Config N.val)
    (hδQ:δQ≤1)(hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (keys:Finset (ActualOldNativeReverseLikelihoodKey432 M.val)):
    (∏l∈keys,(actualOldNativeRawReverseLikelihoodKey432 G (actualOldLocalGaugeField432 g U) a b l:ℂ))=
      ∏l∈keys,(actualOldNativeRawReverseLikelihoodKey432 G U a b l:ℂ):=by
  simp_rw [actualOldNativeRawReverseLikelihoodKeyGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b g U hδQ hδF hF]

theorem actualOldNativeRawReverseLikelihoodKeyOwnerBorel432(hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (keys:Finset (ActualOldNativeReverseLikelihoodKey432 M.val)):
    Measurable (fun U:Config N.val=>∏l∈keys,(actualOldNativeRawReverseLikelihoodKey432 G U a b l:ℂ)):=
  Finset.measurable_prod _ (fun l _=>Complex.continuous_ofReal.measurable.comp
    (actualOldNativeRawReverseLikelihoodKeyBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδF hF l))

theorem actualOldNativeRawReverseLikelihoodKeyFullProd432(U:Config N.val):
    (∏l:ActualOldNativeReverseLikelihoodKey432 M.val,actualOldNativeRawReverseLikelihoodKey432 G U a b l)=
      ∏l:Site M.val×Option (Fin 4),actualOldNativeRawReverseLikelihood432 G U a b l:=by
  let e:Site M.val×Option (Fin 4)≃ActualOldNativeReverseLikelihoodKey432 M.val:=
    (actualOldNativeSiteEquiv432 M).prodCongr (Equiv.refl _)
  calc
    _=∏l:Site M.val×Option (Fin 4),actualOldNativeRawReverseLikelihoodKey432 G U a b (e l):=
      (Equiv.prod_comp e (actualOldNativeRawReverseLikelihoodKey432 G U a b)).symm
    _=_:=by
      apply Finset.prod_congr rfl
      intro l _
      exact actualOldNativeRawReverseLikelihoodKeyRead432 G U a b l.1 l.2

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawReverseLikelihoodKeyGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawReverseLikelihoodKeyBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawReverseLikelihoodKeyOwnerGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawReverseLikelihoodKeyOwnerBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawReverseLikelihoodKeyFullProd432
