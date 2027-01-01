import Mathlib.MeasureTheory.Measure.Haar.Unique
import ActualOldNativeChordContinuousCore432
import Mathlib.Analysis.CStarAlgebra.Classes
import OriginalActualNativeCurvatureChord851
import Mathlib.MeasureTheory.Integral.Pi
/-! Exact original fixed-predictor block noise kernel. The primary
definition is exp(-βκ*s(V Q⁻¹)) with s=chord²/2, against the real
actual compact Haar law. Normalize each true physical coarse bond,
then the complete product on the actual coarse Config. This does
not normalize the interacting full block density. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairReferenceMeasurable851
open MeasureTheory
open scoped BigOperators
noncomputable section
/-- The exact native Haar right-translation proof, replayed without
importing the independent author/target matrix group bridge. -/
theorem actualOldNativeNoiseRightHaar432(q:SU2):
    Measure.map (fun u:SU2=>u*q) gaugeHaar=gaugeHaar:=by
  let μ:=Measure.map (fun u:SU2=>u*q) gaugeHaar
  have hmeas:Measurable (fun u:SU2=>u*q):=measurable_mul_const q
  letI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map hmeas.aemeasurable
  letI:Measure.IsMulLeftInvariant μ:=isMulLeftInvariant_map_mul_right (μ:=gaugeHaar) q
  exact XuGap.ActualSU2HaarU01.haar_unique μ

def actualOldNativeNoiseKernelBare432(β κ:ℝ)(q u:SU2):ℝ:=
  Real.exp (-β*κ*(chord (u*q⁻¹))^2/2)
def actualOldNativeNoiseKernelZ432(β κ:ℝ):ℝ:=
  ∫u:SU2,actualOldNativeNoiseKernelBare432 β κ 1 u ∂gaugeHaar

theorem actualOldNativeNoiseKernelBareContinuous432(β κ:ℝ)(q:SU2):
    Continuous (actualOldNativeNoiseKernelBare432 β κ q):=by
  unfold actualOldNativeNoiseKernelBare432
  have h:Continuous (fun u:SU2=>chord (u*q⁻¹)):=chordContinuous.comp (continuous_mul_const q⁻¹)
  exact Real.continuous_exp.comp ((continuous_const.mul (h.pow 2)).div_const 2)

theorem actualOldNativeNoiseKernelBareIntegrable432(β κ:ℝ)(q:SU2):
    Integrable (actualOldNativeNoiseKernelBare432 β κ q) gaugeHaar:=
  (actualOldNativeNoiseKernelBareContinuous432 β κ q).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem actualOldNativeNoiseKernelZPositive432(β κ:ℝ):0<actualOldNativeNoiseKernelZ432 β κ:=by
  unfold actualOldNativeNoiseKernelZ432 actualOldNativeNoiseKernelBare432
  exact integral_exp_pos (actualOldNativeNoiseKernelBareIntegrable432 β κ 1)

theorem actualOldNativeNoiseKernelSameNormalizer432(β κ:ℝ)(q:SU2):
    (∫u:SU2,actualOldNativeNoiseKernelBare432 β κ q u ∂gaugeHaar)=
      actualOldNativeNoiseKernelZ432 β κ:=by
  let f:=actualOldNativeNoiseKernelBare432 β κ 1
  have h:=integral_map (μ:=gaugeHaar) (measurable_mul_const q⁻¹).aemeasurable
    (f:=f) (by
      rw [actualOldNativeNoiseRightHaar432 q⁻¹]
      exact (actualOldNativeNoiseKernelBareIntegrable432 β κ 1).aestronglyMeasurable)
  rw [actualOldNativeNoiseRightHaar432 q⁻¹] at h
  have he(u:SU2):f (u*q⁻¹)=actualOldNativeNoiseKernelBare432 β κ q u:=by
    simp [f,actualOldNativeNoiseKernelBare432]
  simpa only [actualOldNativeNoiseKernelZ432,he] using h.symm

def actualOldNativeNoiseKernelDensity432(β κ:ℝ)(q u:SU2):ℝ:=
  (actualOldNativeNoiseKernelZ432 β κ)⁻¹*actualOldNativeNoiseKernelBare432 β κ q u

theorem actualOldNativeNoiseKernelDensityPositive432(β κ:ℝ)(q u:SU2):
    0<actualOldNativeNoiseKernelDensity432 β κ q u:=by
  exact mul_pos (inv_pos.mpr (actualOldNativeNoiseKernelZPositive432 β κ)) (Real.exp_pos _)

theorem actualOldNativeNoiseKernelDensityUnit432(β κ:ℝ)(q:SU2):
    Integrable (actualOldNativeNoiseKernelDensity432 β κ q) gaugeHaar∧
    (∫u:SU2,actualOldNativeNoiseKernelDensity432 β κ q u ∂gaugeHaar)=1:=by
  constructor
  · exact (actualOldNativeNoiseKernelBareIntegrable432 β κ q).const_mul _
  · unfold actualOldNativeNoiseKernelDensity432
    rw [integral_const_mul,actualOldNativeNoiseKernelSameNormalizer432]
    exact inv_mul_cancel₀ (actualOldNativeNoiseKernelZPositive432 β κ).ne'

theorem actualOldNativeNoiseBlockKernelUnit432(n:ℕ)(β κ:ℝ)(Q:Config n):
    let K:=fun V:Config n=>∏e:Link n,actualOldNativeNoiseKernelDensity432 β κ (Q e) (V e)
    Integrable K (linkMeasure n) ∧
      (∫V:Config n,K V ∂linkMeasure n)=1:=by
  classical
  intro K
  change Integrable K (Measure.pi (fun _:Link n=>gaugeHaar))∧(∫V:Config n,K V ∂Measure.pi (fun _:Link n=>gaugeHaar))=1
  constructor
  · exact Integrable.fintype_prod_dep (μ:=fun _:Link n=>gaugeHaar)
      (fun e=>(actualOldNativeNoiseKernelDensityUnit432 β κ (Q e)).1)
  · unfold K
    rw [integral_fintype_prod_eq_prod]
    simp_rw [(actualOldNativeNoiseKernelDensityUnit432 β κ _).2]
    simp
/-- Literal original block product normalizer and one exponent of
the original physical positive coarse bond scalar energy. -/
theorem actualOldNativeNoiseBlockKernelProduct432(n:ℕ)(β κ:ℝ)(Q V:Config n):
    (∏e:Link n,actualOldNativeNoiseKernelDensity432 β κ (Q e) (V e))=
      ((actualOldNativeNoiseKernelZ432 β κ)⁻¹)^(Fintype.card (Link n))*
      Real.exp (-β*κ*(∑e:Link n,(chord (V e*(Q e)⁻¹))^2)/2):=by
  classical
  simp only [actualOldNativeNoiseKernelDensity432,actualOldNativeNoiseKernelBare432,Finset.prod_mul_distrib]
  rw [Finset.prod_const,Finset.card_univ,←Real.exp_sum]
  congr 1
  congr 1
  rw [←Finset.sum_div,←Finset.mul_sum]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeNoiseKernelZPositive432
#print axioms Step17Source.Occupied.Marked.actualOldNativeNoiseKernelSameNormalizer432
#print axioms Step17Source.Occupied.Marked.actualOldNativeNoiseKernelDensityUnit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeNoiseBlockKernelUnit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeNoiseBlockKernelProduct432
