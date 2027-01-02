import ActualEmittedCrossTraceGaussianJan02
import ActualIntrinsicNativeUsedCoordinateReplayJan02

/-! Exact original own-window Gaussian replay requires L
only on ACTIVE physical columns. The original inactive
identity completion masks L to zero before Gram/source
formation. Its actual primitive read packet registers
only selected active-potential row columns, not arbitrary
raw L entries on inactive columns. Thus the older all-patch
raw L premise is unnecessarily strong. No new read or
standardized coordinate is inserted. -/
namespace XuGap.Sprint19
open Matrix Finset
open scoped BigOperators Matrix
noncomputable section
variable {I G R:Type*}[DecidableEq G][Fintype R]
variable (loc:I↪G)(P:I→Finset G)(hc:∀i,loc i∈P i)
variable (S S':Finset G)(hS:∀i,loc i∈S)(hS':∀i,loc i∈S')
variable (A A':Rows G R)
local notation "W"=>actualEmittedPhysicalTraceWindowsJan02 loc S P hc hS
local notation "W'"=>actualEmittedPhysicalTraceWindowsJan02 loc S' P hc hS'
variable (i:I)
variable (hm:∀x∈P i,x∈S↔x∈S')
variable (hL:∀x∈P i,x∈S→∀r,A.L r x=A'.L r x)

/-- Actual original masked coefficient at each patch column,
with zeros on both genuinely inactive columns. -/
theorem actualIntrinsicMaskedCoeffReplayJan02 (x:G)(hx:x∈P i)(r:R):
    W.coeff A r x=W'.coeff A' r x:=by
  unfold Windows.coeff
  by_cases h:x∈S
  · rw [if_pos h,if_pos ((hm x hx).mp h),hL x hx h r]
  · rw [if_neg h,if_neg (fun h'=>h ((hm x hx).mpr h'))]

theorem actualIntrinsicMaskedGramReplayJan02:
    W.gram A i=W'.gram A' i:=by
  classical
  ext x y
  unfold Windows.gram
  simp only [Matrix.of_apply,actualIntrinsicMaskedCoeffReplayJan02 loc P hc S S' hS hS' A A' i hm hL
    x x.property,actualIntrinsicMaskedCoeffReplayJan02 loc P hc S S' hS hS' A A' i hm hL y y.property]
  rw [hm x x.property]

/-- A row offset must agree only when at least one actual
active patch column has nonzero L. The source supplier
registers ALL true possible selected incident rows before
numeric evaluation, which is stronger than this premise. -/
variable (hf:∀r,(∃x∈P i,x∈S∧A.L r x≠0)→A.f r=A'.f r)
theorem actualIntrinsicMaskedSourceReplayJan02:
    W.source A i=W'.source A' i:=by
  classical
  funext x
  unfold Windows.source
  apply Finset.sum_congr rfl
  intro r _
  rw [←actualIntrinsicMaskedCoeffReplayJan02 loc P hc S S' hS hS' A A' i hm hL x x.property r]
  by_cases hz:W.coeff A r x=0
  · rw [hz,zero_mul,zero_mul]
  · have hx:(x:G)∈S:=by
      by_contra h
      exact hz (by simp [Windows.coeff,actualEmittedPhysicalTraceWindowsJan02,h])
    have hn:A.L r x≠0:=by
      intro h
      exact hz (by simp [Windows.coeff,actualEmittedPhysicalTraceWindowsJan02,hx,h])
    rw [hf r ⟨x.val,x.property,hx,hn⟩]

theorem actualIntrinsicMaskedColumnReplayJan02:
    W.col A i=W'.col A' i:=by
  classical
  unfold Windows.col
  rw [actualIntrinsicMaskedGramReplayJan02 loc P hc S S' hS hS' A A' i hm hL]
  rfl

theorem actualIntrinsicMaskedMeanReplayJan02:
    W.mean A i=W'.mean A' i:=by
  unfold Windows.mean
  rw [actualIntrinsicMaskedColumnReplayJan02 loc P hc S S' hS hS' A A' i hm hL,
    actualIntrinsicMaskedSourceReplayJan02 loc P hc S S' hS hS' A A' i hm hL hf]

theorem actualIntrinsicMaskedEntryReplayJan02(x:G):
    W.entry A i x=W'.entry A' i x:=by
  classical
  unfold Windows.entry
  change (if hx:x∈P i then W.col A i ⟨x,hx⟩ else 0)=
    (if hx:x∈P i then W'.col A' i ⟨x,hx⟩ else 0)
  rw [actualIntrinsicMaskedColumnReplayJan02 loc P hc S S' hS hS' A A' i hm hL]

theorem actualIntrinsicMaskedCovReplayJan02
    (hm:∀i,∀x∈P i,x∈S↔x∈S')
    (hL:∀i,∀x∈P i,x∈S→∀r,A.L r x=A'.L r x):
    W.cov A=W'.cov A':=by
  classical
  ext i j
  unfold Windows.cov
  simp only [Matrix.of_apply]
  change (W.entry A i (loc j)+W.entry A j (loc i))/2=
    (W'.entry A' i (loc j)+W'.entry A' j (loc i))/2
  rw [actualIntrinsicMaskedEntryReplayJan02 loc P hc S S' hS hS' A A' i (hm i) (hL i),
    actualIntrinsicMaskedEntryReplayJan02 loc P hc S S' hS hS' A A' j (hm j) (hL j)]

end
end XuGap.Sprint19

namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {I J G R:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
  [DecidableEq G][Fintype R]
variable (w:Windows I G)(v:Windows J G)(A A':Rows G R)
variable (himage:Set.range w.loc=Set.range v.loc)
local notation "e"=>actualCrossTraceCoordinateEquivJan02 w v himage
variable (hpatch:∀i,w.patch i=v.patch (e i))
variable (hm:∀i x,x∈w.patch i→(x∈w.active↔x∈v.active))
variable (hL:∀i x,x∈w.patch i→x∈w.active→∀r,A.L r x=A'.L r x)

/-- Same physical original windows under literal location
reindexing, requiring only genuinely active L reads. -/
theorem actualIntrinsicCrossMaskedWindowCovJan02:
    w.cov A=(v.cov A').submatrix e e:=by
  let v0:=actualCrossTraceOutputWindowJan02 v e
  have hl:v0.loc=w.loc:=by
    ext i
    exact actualCrossTraceCoordinateAtJan02 w v himage i
  have hp:v0.patch=w.patch:=by funext i;exact (hpatch i).symm
  have hv:v0=actualEmittedPhysicalTraceWindowsJan02 w.loc v.active w.patch
      w.center (fun i=>by rw [←hl];exact v0.live i):=by
    cases v0
    cases hl
    cases hp
    rfl
  have hw:w=actualEmittedPhysicalTraceWindowsJan02 w.loc w.active w.patch w.center w.live:=by
    cases w;rfl
  rw [←actualCrossTraceReindexedCovJan02 v A' e,hv,hw]
  exact actualIntrinsicMaskedCovReplayJan02 w.loc w.patch w.center w.active v.active
    w.live (fun i=>by rw [←hl];exact v0.live i) A A' hm hL

theorem actualIntrinsicCrossMaskedWindowMeanJan02
    (hf:∀i r,(∃x∈w.patch i,x∈w.active∧A.L r x≠0)→A.f r=A'.f r)(i:I):
    w.mean A i=v.mean A' (e i):=by
  let v0:=actualCrossTraceOutputWindowJan02 v e
  have hl:v0.loc=w.loc:=by
    ext i
    exact actualCrossTraceCoordinateAtJan02 w v himage i
  have hp:v0.patch=w.patch:=by funext i;exact (hpatch i).symm
  have hv:v0=actualEmittedPhysicalTraceWindowsJan02 w.loc v.active w.patch
      w.center (fun i=>by rw [←hl];exact v0.live i):=by
    cases v0
    cases hl
    cases hp
    rfl
  have hw:w=actualEmittedPhysicalTraceWindowsJan02 w.loc w.active w.patch w.center w.live:=by
    cases w;rfl
  rw [←actualCrossTraceReindexedMeanJan02 v A' e i,hv,hw]
  exact actualIntrinsicMaskedMeanReplayJan02 w.loc w.patch w.center w.active v.active
    w.live (fun i=>by rw [←hl];exact v0.live i) A A' i (hm i) (hL i) (hf i)

/-- Exact same signed normalized Gaussian on physical
Used, with its true original inverse of principal covariance.
No additional inactive L data in the source assumption. -/
theorem actualIntrinsicCrossMaskedWindowIntegralJan02
    (hC:(w.cov A).PosDef)(hD:(v.cov A').PosDef)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (f:(I→ℝ)→ℂ)(f':(J→ℝ)→ℂ)
    (hf:∀z,f z=f' (z∘e.symm)):
    (∫z:I→ℝ,f z*actualComplexDensity (y⁻¹•(w.cov A)⁻¹) β z)=
      ∫z:J→ℝ,f' z*actualComplexDensity (y⁻¹•(v.cov A')⁻¹) β z:=by
  have hcv:=actualIntrinsicCrossMaskedWindowCovJan02 w v A A' himage hpatch hm hL
  have hp:=actualCrossTracePrecisionJan02 w v himage _ _ hC hD hcv y
  exact actualCrossTraceIntegralJan02 w v himage _ _ (hD.inv.smul (inv_pos.mpr hy)) hp β hβ f f' hf

end
end Step17Source.Occupied.HardTwo
