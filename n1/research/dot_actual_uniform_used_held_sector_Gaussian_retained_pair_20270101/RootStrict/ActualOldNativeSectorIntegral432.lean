import ActualOldNativeSectorProductBorel432
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact original (10.10) profile resolution under a single measure.
With the same actual physical Borel U and Q, every sector-multiplied
integrable observation is integrable and the finite sector integrals
sum back to the original observation. This is not a product-law or
independence assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators
open MeasureTheory
variable {Z:Type}[MeasurableSpace Z]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U:Z→Config N.val)(Ubar:Config N.val)(W:Config M.val)(Q:Z→Config M.val)(cut:ℕ)
variable (χ:ℝ→ℝ)(aF aN:ℝ)
local notation "P" => fun (Sf:Finset (RegisteredFace N.val)) (Sn:Finset (RegisteredBond M.val)) (x:Z)=>
  actualOldNativeOriginalSectorProduct432 S step row v (U x) Ubar W (Q x) cut Sf Sn χ aF aN
variable (hχrange:∀z:ℝ,0≤z→0≤χ z∧χ z≤1)
include hχrange
theorem actualOldNativeSectorProductLeOne432
    (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(x:Z):
    P Sf Sn x≤1:=by
  classical
  have hn:∀sf sn,0≤P sf sn x:=fun sf sn=>
    actualOldNativeSectorProductNonneg432 S step row v (U x) Ubar W (Q x) cut χ aF aN sf sn hχrange
  have hS:∀sf:Finset (RegisteredFace N.val),0≤∑sn:Finset (RegisteredBond M.val),P sf sn x:=
    fun sf=>Finset.sum_nonneg (fun sn _=>hn sf sn)
  calc
    P Sf Sn x ≤ ∑sn:Finset (RegisteredBond M.val),P Sf sn x:=
      Finset.single_le_sum (fun sn _=>hn Sf sn) (Finset.mem_univ Sn)
    _ ≤ ∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),P sf sn x:=
      Finset.single_le_sum (fun sf _=>hS sf) (Finset.mem_univ Sf)
    _=1:=actualOldNativeOriginalSectorPartition432 S step row v (U x) Ubar W (Q x) cut χ aF aN

theorem actualOldNativeSectorWeightedIntegrable432
    (hU:Measurable U)(hQ:Measurable Q)(hχ:Measurable χ)
    (μ:Measure Z)(F:Z→ℝ)(hF:Integrable F μ)
    (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val)):
    Integrable (fun x=>F x*P Sf Sn x) μ:=by
  have hP:=actualOldNativeOriginalSectorProductBorel432 S step row v U Ubar W Q cut χ aF aN Sf Sn hU hQ hχ
  apply hF.norm.mono' (hF.aestronglyMeasurable.mul hP.aestronglyMeasurable)
  filter_upwards [] with x
  have hn:=actualOldNativeSectorProductNonneg432 S step row v (U x) Ubar W (Q x) cut χ aF aN Sf Sn hχrange
  have hu:=actualOldNativeSectorProductLeOne432 S step row v U Ubar W Q cut χ aF aN hχrange Sf Sn x
  change ‖F x*P Sf Sn x‖≤‖F x‖
  rw [norm_mul,show ‖P Sf Sn x‖=P Sf Sn x from (Real.norm_eq_abs _).trans (abs_of_nonneg hn)]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

theorem actualOldNativeOriginalSectorIntegral432
    (hU:Measurable U)(hQ:Measurable Q)(hχ:Measurable χ)
    (μ:Measure Z)(F:Z→ℝ)(hF:Integrable F μ):
    (∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),
      ∫x,F x*P sf sn x∂μ)=∫x,F x∂μ:=by
  classical
  have hp:∀sf sn,Integrable (fun x=>F x*P sf sn x) μ:=fun sf sn=>
    actualOldNativeSectorWeightedIntegrable432 S step row v U Ubar W Q cut χ aF aN hχrange
      hU hQ hχ μ F hF sf sn
  have hinner:∀sf:Finset (RegisteredFace N.val),
      (∑sn:Finset (RegisteredBond M.val),∫x,F x*P sf sn x∂μ)=
        ∫x,∑sn:Finset (RegisteredBond M.val),F x*P sf sn x∂μ:=by
    intro sf
    exact (integral_finsetSum Finset.univ (fun sn _=>hp sf sn)).symm
  simp_rw [hinner]
  rw [←integral_finsetSum Finset.univ (fun sf _=>integrable_finset_sum _ (fun sn _=>hp sf sn))]
  congr 1
  funext x
  simp_rw [←Finset.mul_sum]
  rw [actualOldNativeOriginalSectorPartition432 S step row v (U x) Ubar W (Q x) cut χ aF aN,mul_one]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalSectorIntegral432
