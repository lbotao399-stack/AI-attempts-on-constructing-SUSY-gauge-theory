import ActualOldNativeRawLocalTreeTaggedIntegral432
import ActualOldNativeRawJointTagWeight432
import Mathlib.Data.Complex.BigOperators
/-! Exact original forward joint tag integral as the same original
uniform-reference × relative-likelihood integral over the exact
actual tree gauge slice. Finite tag sum keeps each tag's own slice
and requires genuine physical integrability before exchanging sum
and integral. No normalization after tag-dependent moving U. -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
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
variable (hδQ:δQ≤1)
abbrev SiteAssignment432(M:ℕ)(TagA:Type):Type:=Site M→TagA
abbrev BondAssignment432(M:ℕ)(TagB:Type):Type:=Link M→TagB

def actualOldNativeTagReferenceProduct432(a:Site M.val→TagA)(b:Link M.val→TagB):ℝ:=
  (∏ y:Site M.val,actualOldUniformReference432 TagA (a y))*
  (∏ e:Link M.val,actualOldUniformReference432 TagB (b e))

def actualOldNativeFixedTagForwardRead432(a:Site M.val→TagA)(b:Link M.val→TagB)
    (w:Config N.val→ℂ)(f:Config M.val→ℂ)(U:Config N.val):ℂ:=
  w U*(actualOldNativeRawJointTagWeight432 G U a b:ℂ)*f (rawPredictor432 G U a b hδQ)

theorem actualOldNativeFixedTagForwardReference432(a:Site M.val→TagA)(b:Link M.val→TagB)
    (w:Config N.val→ℂ)(f:Config M.val→ℂ)(U:Config N.val):
    actualOldNativeFixedTagForwardRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ a b w f U=
      (actualOldNativeTagReferenceProduct432 a b:ℂ)*
      actualOldNativeFixedTagRawWeightRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ w f U:=by
  unfold actualOldNativeFixedTagForwardRead432 actualOldNativeFixedTagRawWeightRead432
  have hfac:(actualOldNativeTagReferenceProduct432 a b:ℂ)*
      (∏l:Site M.val×Option (Fin 4),(actualOldNativeRawReverseLikelihood432 G U a b l:ℂ))=
      (actualOldNativeRawJointTagWeight432 G U a b:ℂ):=by
    rw [←Complex.ofReal_prod,←Complex.ofReal_mul]
    exact congrArg (fun x:ℝ=>(x:ℂ)) (actualOldNativeRawJointTagRelativeFactor432 G U a b)
  rw [←hfac]
  ring

theorem actualOldNativeFixedTagForwardIntegral432(a:Site M.val→TagA)(b:Link M.val→TagB)
    (w:Config N.val→ℂ)(f:Config M.val→ℂ)(tag:Site M.val→FrameOrder)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hwM:Measurable w)(hf:Measurable f)
    (hw:∀U:Config N.val,w (actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U)=w U):
    let F:=actualOldNativeFixedTagForwardRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ a b w f
    (∫ U,F U ∂linkMeasure N.val)=
      ∫ v,F (actualOldRawLocalFillFree432 step hNM tag v) ∂actualOldRawLocalFreeMeasure432 step hNM tag:=by
  intro F
  dsimp [F]
  simp_rw [actualOldNativeFixedTagForwardReference432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ a b w f]
  rw [integral_const_mul,integral_const_mul]
  rw [actualOldNativeFixedTagRawWeightReadIntegral432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ
    w f tag hδF hF hwM hf hw]

theorem actualOldNativeForwardAllTagIntegral432
    (w:(Site M.val→TagA)→(Link M.val→TagB)→Config N.val→ℂ)
    (f:(Site M.val→TagA)→(Link M.val→TagB)→Config M.val→ℂ)
    (tag:(Site M.val→TagA)→(Link M.val→TagB)→Site M.val→FrameOrder)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hwM:∀a b,Measurable (w a b))(hf:∀a b,Measurable (f a b))
    (hw:∀a b U,w a b (actualOldLocalGaugeField432
      (actualOldNativeRawLocalTreeGauge432 step hNM (tag a b) U) U)=w a b U)
    (hI:∀a b,Integrable (actualOldNativeFixedTagForwardRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      hδQ a b (w a b) (f a b)) (linkMeasure N.val)):
    (∫ U,∑a:Site M.val→TagA,∑b:Link M.val→TagB,
      actualOldNativeFixedTagForwardRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ a b (w a b) (f a b) U
        ∂linkMeasure N.val)=
      ∑a:Site M.val→TagA,∑b:Link M.val→TagB,
        ∫ v,actualOldNativeFixedTagForwardRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ
          a b (w a b) (f a b) (actualOldRawLocalFillFree432 step hNM (tag a b) v)
          ∂actualOldRawLocalFreeMeasure432 step hNM (tag a b):=by
  classical
  rw [integral_finset_sum _ (fun a _=>integrable_finset_sum _ (fun b _=>hI a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun b _=>hI a b)]
  apply Finset.sum_congr rfl
  intro b _
  exact actualOldNativeFixedTagForwardIntegral432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ
    a b (w a b) (f a b) (tag a b) hδF hF (hwM a b) (hf a b) (hw a b)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedTagForwardReference432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedTagForwardIntegral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeForwardAllTagIntegral432
