import ActualOldReverseHeldTaggedSixEnergyMeasurable432
import ActualOldOwnerProfileFactors432
import ActualOldReverseHeldWeightedAffineOwnerValues432

/-! Direct actual old weighted affine current and original
mandatory profile Borel source. The physical chart norm is
computed from actual held coordinate (same used completion),
not independently chosen. True q coverage-test register
is the original Borel Boolean predicate; never differentiate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualOldReverseRawTaggedPredictor432 ActualNativeCurvatureChord851
  ActualChosenSeedSector851
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "R" => ActualOldAllChannelInputRow432 N M
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable (A0:ActualOrdinaryHeldPhysicalCoordinates N I R)

theorem actualOldReverseHeldCoordinateMeasurable432(q:Link N.val×Fin 3):
    Measurable (fun z:A0.used→ℝ=>actualHeldCoordinate A0.w A0.rows
      (Real.sqrt A0.y)⁻¹ (actualHeldCompletion A0.used z A0.unused) q):=
  actualHeldCoordinate_measurable432 A0.w (fun _ : A0.used→ℝ=>A0.rows)
    (fun _ _=>measurable_const) (fun _=>measurable_const)
    (fun z=>actualHeldCompletion A0.used z A0.unused)
    (actualOldHeldCompletionMeasurable432 A0) _ q

theorem actualOldReverseHeldWeightedAffineCurrentMeasurable432
    (h:H)(p:InputRow F B):
    Measurable (fun z=>actualOldReverseHeldWeightedAffineCurrent432 A0 z h p):=by
  unfold actualOldReverseHeldWeightedAffineCurrent432
  apply Measurable.add _ measurable_const
  apply Finset.measurable_sum _
  intro q _
  exact measurable_const.mul (actualOldReverseHeldCoordinateMeasurable432 A0 q)

def actualOldReverseHeldPhysicalLinkRadius432(z:A0.used→ℝ)(e:Link N.val):ℝ:=
  Real.sqrt (∑a:Fin 3,(actualHeldCoordinate A0.w A0.rows (Real.sqrt A0.y)⁻¹
    (actualHeldCompletion A0.used z A0.unused) (e,a))^2)

theorem actualOldReverseHeldPhysicalLinkRadiusMeasurable432(e:Link N.val):
    Measurable (fun z=>actualOldReverseHeldPhysicalLinkRadius432 A0 z e):=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ (fun a _=>
    (actualOldReverseHeldCoordinateMeasurable432 A0 (e,a)).pow 2))

theorem actualOldOwnerHaarSincRatioMeasurable432:
    Measurable actualOldOwnerHaarSincRatio432:=by
  classical
  unfold actualOldOwnerHaarSincRatio432
  exact measurable_const.piecewise isClosed_singleton.measurableSet
    ((Real.continuous_sin.measurable.div measurable_id).pow 2)

variable {Z:Type*}[MeasurableSpace Z]
variable (X:Z→Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (τ:ℝ)(hτ:∀z,(X z).t=τ)
variable (χ rho:ℝ→ℝ)(hχ:Measurable χ)(hρ:Measurable rho)
variable (δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
variable (covered:Site N.val→Bool)(bad:Z→Site N.val→Bool)(active:Link N.val→Bool)
variable (rlink:Z→Link N.val→ℝ)(hr:∀e,Measurable (fun z=>rlink z e))
variable (hF:∀p,Measurable (fun z=>chord ((X z).fineGroup p)))
variable (hB:∀b,Measurable (fun z=>chord ((X z).noiseGroup b)))
variable (hbad:∀x,MeasurableSet {z:Z|bad z x=true})

include hτ hχ hρ hr hF hB hbad in
theorem actualOldOwnerProfileMeasurable432(l:ActualOldOwnerProfileKey432 F B N.val):
    Measurable (fun z=>actualOldOwnerProfileValue432 (X z) χ rho δ W cchart
      Sf Sn covered (bad z) active (rlink z) l):=by
  classical
  have hsmall (a:ℝ)(f:Z→ℝ)(hf:Measurable f):
      Measurable (fun z=>smallProfile χ a (f z)):=by
    unfold smallProfile
    fun_prop
  have hlarge (a:ℝ)(f:Z→ℝ)(hf:Measurable f):
      Measurable (fun z=>largeProfile χ a (f z)):=by
    unfold largeProfile
    exact measurable_const.sub (hsmall a f hf)
  rcases l with p|b|x|e|e
  · by_cases h:p∈Sf
    · simpa [actualOldOwnerProfileValue432,h,hτ] using
        Complex.measurable_ofReal.comp (hlarge (δ*τ) _ (hF p))
    · simpa [actualOldOwnerProfileValue432,h,hτ] using
        Complex.measurable_ofReal.comp (hsmall (δ*τ) _ (hF p))
  · by_cases h:b∈Sn
    · simpa [actualOldOwnerProfileValue432,h,hτ] using
        Complex.measurable_ofReal.comp (hlarge (W*τ) _ (hB b))
    · simpa [actualOldOwnerProfileValue432,h,hτ] using
        Complex.measurable_ofReal.comp (hsmall (W*τ) _ (hB b))
  · by_cases h:covered x=true
    · simpa [actualOldOwnerProfileValue432,h] using
        (measurable_const (α:=Z) (a:=(1:ℂ)))
    · simp only [actualOldOwnerProfileValue432,h,if_false]
      exact measurable_const.piecewise (hbad x) measurable_const
  · by_cases h:active e=true
    · simpa [actualOldOwnerProfileValue432,h,hτ] using
        Complex.measurable_ofReal.comp (hsmall (cchart*τ) _ (hr e))
    · simpa [actualOldOwnerProfileValue432,h] using
        (measurable_const (α:=Z) (a:=(1:ℂ)))
  · by_cases h:active e=true
    · simpa [actualOldOwnerProfileValue432,h] using
        Complex.measurable_ofReal.comp ((hρ.comp (hr e)).mul
          (actualOldOwnerHaarSincRatioMeasurable432.comp (hr e)))
    · simpa [actualOldOwnerProfileValue432,h] using
        (measurable_const (α:=Z) (a:=(1:ℂ)))

end
end Step17Source.Occupied.Marked
