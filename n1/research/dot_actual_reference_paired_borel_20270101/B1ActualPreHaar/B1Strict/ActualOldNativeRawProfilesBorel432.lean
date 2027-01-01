import ActualOldNativeRawFineBadBorel432
import ActualOldNativeOwnerProfileHaarFactorSplit432
import ActualOldNativeHeldProfileRegistration432
import ActualOldNativeSectorProductBorel432
/-! Exact original five raw pre-Haar profile factors are Borel.
Fine/noise use actual registered group reads; actual input Bad uses
the true finite plaquette vertices and strict chord threshold;
coverage/active are fixed roster flags; raw angle is the actual
compact relative group read. No fictitious profile bank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualChosenSeedSector851
 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFrameRowMinimizer851
open MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
variable {N M:ℕ+}
local instance b1RawProfNW9411:NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawProfMW9411:NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
 (v:ActualPhysicalRowScalars)(Ubar:Config N.val)(W:Config M.val)(Q:Config N.val→Config M.val)(cut:ℕ)
 (covered:Site N.val→Bool)(active:Link N.val→Bool)(χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
 (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
local notation "X"=>fun U:Config N.val=>registeredOrdinaryInput S step row v U Ubar W (Q U) cut
theorem actualOldNativeRawPreHaarProfileBorel432(hQ:Measurable Q)(hχ:Measurable χ)(hρ:Measurable rho)
    (l:ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val):
    Measurable (fun U:Config N.val=>actualOldNativeOwnerPreHaarProfileValue432 (X U) χ rho δ Wth cchart Sf Sn
      covered (actualOldNativeFineBad432 U v.t) active (fun e=>angle (U e*(Ubar e)⁻¹)) l):=by
  classical
  have hReal:∀f:Config N.val→ℝ,Measurable f→Measurable (fun U:Config N.val=>(f U:ℂ)):=
    fun f hf=>Complex.continuous_ofReal.measurable.comp hf
  have hAngle(e:Link N.val):Measurable (fun U:Config N.val=>angle (U e*(Ubar e)⁻¹)):=
    actualOldCompactAngleContinuous432.measurable.comp ((measurable_pi_apply e).mul measurable_const)
  rcases l with p|l
  · have h:=hχ.comp (((actualOldCompactChordContinuous432.measurable.comp
      (actualOldNativeFineGroupBorel432 S step row v id Ubar W Q cut measurable_id p)).div_const (δ*v.t)).pow_const 2)
    change Measurable (fun U:Config N.val=>if p∈Sf then (largeProfile χ (δ*v.t) (chord ((X U).fineGroup p)):ℂ)
      else (smallProfile χ (δ*v.t) (chord ((X U).fineGroup p)):ℂ))
    by_cases hp:p∈Sf
    · simp only [hp,if_true,largeProfile,smallProfile]
      exact hReal _ (measurable_const.sub h)
    · simp only [hp,if_false,smallProfile]
      exact hReal _ h
  rcases l with b|l
  · have h:=hχ.comp (((actualOldCompactChordContinuous432.measurable.comp
      (actualOldNativeNoiseGroupBorel432 (U:=id) S step row v Ubar W Q cut hQ b)).div_const (Wth*v.t)).pow_const 2)
    change Measurable (fun U:Config N.val=>if b∈Sn then (largeProfile χ (Wth*v.t) (chord ((X U).noiseGroup b)):ℂ)
      else (smallProfile χ (Wth*v.t) (chord ((X U).noiseGroup b)):ℂ))
    by_cases hb:b∈Sn
    · simp only [hb,if_true,largeProfile,smallProfile]
      exact hReal _ (measurable_const.sub h)
    · simp only [hb,if_false,smallProfile]
      exact hReal _ h
  rcases l with x|l
  · change Measurable (fun U:Config N.val=>if covered x then (1:ℂ) else if actualOldNativeFineBad432 U v.t x then 0 else 1)
    by_cases h:covered x=true
    · simp only [if_pos h];exact measurable_const
    · simp only [if_neg h]
      exact measurable_const.ite (actualOldNativeRawFineBadBorel432 v.t x) measurable_const
  rcases l with e|e
  · have h:=hχ.comp (((hAngle e).div_const (cchart*v.t)).pow_const 2)
    change Measurable (fun U:Config N.val=>if active e then (smallProfile χ (cchart*v.t) (angle (U e*(Ubar e)⁻¹)):ℂ) else 1)
    by_cases he:active e=true
    · simp only [he,if_true,smallProfile];exact hReal _ h
    · simp only [if_neg he];exact measurable_const
  · change Measurable (fun U:Config N.val=>if active e then (rho (angle (U e*(Ubar e)⁻¹)):ℂ) else 1)
    by_cases he:active e=true
    · simp only [if_pos he];exact hReal _ (hρ.comp (hAngle e))
    · simp only [if_neg he];exact measurable_const
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPreHaarProfileBorel432
