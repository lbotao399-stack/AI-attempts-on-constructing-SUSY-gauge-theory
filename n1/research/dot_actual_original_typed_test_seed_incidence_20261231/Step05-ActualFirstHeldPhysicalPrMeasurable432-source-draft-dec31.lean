import Step05ActualFirstHeldFullPrReentry432
import Step05ActualFirstHeldRawTaggedSixEnergyMeasurable432
import ActualOldReverseHeldAffineProfileMeasurable432

/-! The actual first physical q finite flag predicate and all five
original Pr numerical factors measurable on one held completion.
No derivative through Borel selection. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01 ActualPhysicalRowPriceBinding851
  ActualNativeCurvatureChord851 ActualChosenSeedSector851
open MeasureTheory Set
open scoped BigOperators
variable {N M:ℕ+}{Z I R KL:Type}[MeasurableSpace Z]
 [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (A:ActualFirstHeldPhysicalCoordinates N I R)

theorem actualFirstHeldCoordinateMeasurable432(q:Link (N*2).val×Fin 3):
    Measurable (fun z:A.used→ℝ=>actualHeldCoordinate A.w A.rows
      (Real.sqrt A.y)⁻¹ (actualHeldCompletion A.used z A.unused) q):=
  actualHeldCoordinate_measurable432 A.w (fun _ : A.used→ℝ=>A.rows)
    (fun _ _=>measurable_const) (fun _=>measurable_const)
    (fun z=>actualHeldCompletion A.used z A.unused)
    (actualFirstHeldCompletionMeasurable432 A) _ q

theorem actualFirstHeldAffineCurrentMeasurable432(k:R):
    Measurable (fun z:A.used→ℝ=>actualFirstHeldAffineCurrent432 A z k):=by
  simp only [actualFirstHeldAffineCurrent_read432]
  apply measurable_const.add
  apply Finset.measurable_sum _
  intro i _
  exact measurable_const.mul (actualFirstHeldCoordinateMeasurable432 A (A.w.loc i))

theorem actualFirstOriginalQBadSetMeasurable432(X0:Z→X)(x:NativeSite (N*2).val)
    (τ:ℝ)(hτ:∀z,(X0 z).t=τ)
    (hshape:∀p,∃s:Finset(NativeSite (N*2).val),∀z,
      actualOriginalFineFaceIncident (X0 z) p=s)
    (hF:∀p,Measurable (fun z=>chord ((X0 z).fineGroup p))):
    MeasurableSet {z:Z|x∈actualOriginalFineBadSites (X0 z)}:=by
  classical
  let s:=fun p=>Classical.choose (hshape p)
  have hs:∀p z,actualOriginalFineFaceIncident (X0 z) p=s p:=fun p=>Classical.choose_spec (hshape p)
  have he:{z:Z|x∈actualOriginalFineBadSites (X0 z)}=
      ⋃p:F,{z:Z|τ<chord ((X0 z).fineGroup p) ∧ x∈s p}:=by
    ext z
    simp [actualOriginalFineBadSites,actualOriginalStrongFineFace,hτ,hs]
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  by_cases hx:x∈s p
  · simpa [hx] using measurableSet_lt measurable_const (hF p)
  · simp [hx]

theorem actualFirstHeldPrNumericalMeasurable432
    (X0:Z→X)(τ:ℝ)(hτ:∀z,(X0 z).t=τ)
    (χ:ℝ→ℝ)(hχ:Measurable χ)(δ W:ℝ)
    (regular:Finset (Link (N*2).val))(Sf:Finset F)(Sn:Finset B)
    (selectedK:Finset KL)(originalSupport:KL→Finset(NativeSite (N*2).val))
    (chart haar:Z→ActualFirstOriginalRegularLink432 N regular→ℝ)
    (hchart:∀e,Measurable (fun z=>chart z e))(hhaar:∀e,Measurable (fun z=>haar z e))
    (hF:∀p,Measurable (fun z=>chord ((X0 z).fineGroup p)))
    (hB:∀b,Measurable (fun z=>chord ((X0 z).noiseGroup b)))
    (hshape:∀p,∃s:Finset(NativeSite (N*2).val),∀z,
      actualOriginalFineFaceIncident (X0 z) p=s)
    (l:ActualFirstOriginalPhysicalPr432 N F B regular):
    Measurable (fun z=>actualFirstOriginalPrValue432 N regular Sf Sn
      (fun p=>smallProfile χ (δ*τ) (chord ((X0 z).fineGroup p)))
      (fun b=>smallProfile χ (W*τ) (chord ((X0 z).noiseGroup b)))
      (fun x=>decide (actualOriginalQEligible432 selectedK originalSupport x))
      (actualOriginalQValue432 (X0 z)) (chart z) (haar z) l) := by
  classical
  have hsmall(a:ℝ)(f:Z→ℝ)(hf:Measurable f):
      Measurable (fun z=>smallProfile χ a (f z)):=by unfold smallProfile;fun_prop
  rcases l with p|b|x|e|e
  · by_cases h:p∈Sf
    · simpa [actualFirstOriginalPrValue432,h] using Complex.measurable_ofReal.comp
        (measurable_const.sub (hsmall (δ*τ) _ (hF p)))
    · simpa [actualFirstOriginalPrValue432,h] using Complex.measurable_ofReal.comp (hsmall (δ*τ) _ (hF p))
  · by_cases h:b∈Sn
    · simpa [actualFirstOriginalPrValue432,h] using Complex.measurable_ofReal.comp
        (measurable_const.sub (hsmall (W*τ) _ (hB b)))
    · simpa [actualFirstOriginalPrValue432,h] using Complex.measurable_ofReal.comp (hsmall (W*τ) _ (hB b))
  · by_cases h:actualOriginalQEligible432 selectedK originalSupport x
    · simp only [actualFirstOriginalPrValue432,decide_eq_true_eq,h,if_true,actualOriginalQValue432]
      exact measurable_const.piecewise (actualFirstOriginalQBadSetMeasurable432 X0 x τ hτ hshape hF) measurable_const
    · simp [actualFirstOriginalPrValue432,h]
  · exact Complex.measurable_ofReal.comp (hchart e)
  · exact Complex.measurable_ofReal.comp (hhaar e)

end Step17Source.Occupied.Marked
