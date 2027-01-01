import ActualChronologicalReferenceInstructionVector432
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute completion leaf for actual physical selected paths.
Inside one fixed actual held chart the series and integral use ONE
positive comparison measure (complex density stays in the payload).
Across distinct already integrated chart records sum numerical
coefficients, never invent a common field space or product law.
The entire finite exterior output coefficient sum is controlled
without target-subset count. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open MeasureTheory Filter
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators Topology
variable {J Out:Type*}[Countable J][Fintype Out][LinearOrder Out]

/-- All-output absolute convergent numeric series cap. Used for
integrated selected components, connected logs and restorations that
do not share a Gaussian coordinate space. -/
theorem actualCountableIntegratedOutputCap
    (a:J→Finset Out→ℂ)(v:Finset Out→ℂ)(c:J→ℝ)
    (hc:Summable c)(hc0:∀i,0≤c i)
    (hcap:∀i,∑o:Finset Out,‖a i o‖≤c i)
    (hsum:∀o:Finset Out,HasSum (fun i=>a i o) (v o)):
    ∑o:Finset Out,‖v o‖≤∑'i,c i:=by
  classical
  have ht: Tendsto (fun s:Finset J=>∑o:Finset Out,‖∑i∈s,a i o‖) atTop
      (𝓝 (∑o:Finset Out,‖v o‖)):=by
    apply tendsto_finsetSum
    intro o _
    exact (show Tendsto (fun s:Finset J=>∑i∈s,a i o) atTop (𝓝 (v o)) from hsum o).norm
  apply le_of_tendsto ht
  filter_upwards [] with s
  calc
    _≤∑o:Finset Out,∑i∈s,‖a i o‖:=
      Finset.sum_le_sum (fun o _=>norm_sum_le _ _)
    _=∑i∈s,∑o:Finset Out,‖a i o‖:=Finset.sum_comm
    _≤∑i∈s,c i:=Finset.sum_le_sum (fun i _=>hcap i)
    _≤∑'i,c i:=hc.sum_le_tsum _ (fun i _=>hc0 i)

/-- Same-held-chart physical path series completion. Every actual
term already has exact common owner/ratio/rare/score coefficient
and density; hcap is from the original shared physical path price,
not an individual-target estimate. -/
theorem actualCountableHeldOutputIntegral
    {Z:Type*}[MeasurableSpace Z](μ:Measure Z)
    (F:J→Finset Out→Z→ℂ)(c:J→ℝ)
    (hc:Summable c)(hc0:∀i,0≤c i)
    (hInt:∀i o,Integrable (F i o) μ)
    (hcap:∀i,∑o:Finset Out,∫z,‖F i o z‖ ∂μ≤c i):
    (∀o:Finset Out,HasSum (fun i=>∫z,F i o z ∂μ) (∫z,∑'i,F i o z ∂μ)) ∧
      (∑o:Finset Out,‖∫z,∑'i,F i o z ∂μ‖)≤∑'i,c i:=by
  classical
  have hnonneg:∀i o,0≤∫z,‖F i o z‖ ∂μ:=fun i o=>
    integral_nonneg (fun z=>norm_nonneg _)
  have hsub:∀i o,(∫z,‖F i o z‖ ∂μ)≤c i:=fun i o=>
    (Finset.single_le_sum (fun j _=>hnonneg i j) (Finset.mem_univ o)).trans (hcap i)
  have hsum:∀o:Finset Out,Summable (fun i=>∫z,‖F i o z‖ ∂μ):=fun o=>
    Summable.of_nonneg_of_le (fun i=>hnonneg i o) (fun i=>hsub i o) hc
  have hLimit:∀o:Finset Out,HasSum (fun i=>∫z,F i o z ∂μ)
      (∫z,∑'i,F i o z ∂μ):=fun o=>
    MeasureTheory.hasSum_integral_of_summable_integral_norm (fun i=>hInt i o) (hsum o)
  refine ⟨hLimit,actualCountableIntegratedOutputCap (fun i o=>∫z,F i o z ∂μ)
    (fun o=>∫z,∑'i,F i o z ∂μ) c hc hc0 ?_ hLimit⟩
  intro i
  exact (Finset.sum_le_sum (fun o _=>norm_integral_le_integral_norm _)).trans (hcap i)

/-- Direct physical complete-vector leaf on one fixed chart. The
actual target path producer supplies each selected vector term
T_i; literal common scalar/complex density is included in T_i
before coefficient extraction. The exact physical path identity
asserts its sum equals the actual full selected source (separate
from this analytic limit receipt). No fictitious common μ across
different graph records. -/
theorem actualCountableHeldPhysicalVectorIntegral
    {Z:Type*}[MeasurableSpace Z](μ:Measure Z)
    (T:J→Z→ExteriorAlgebra ℂ (Out→₀ℂ))
    (V:Z→ExteriorAlgebra ℂ (Out→₀ℂ))
    (c:J→ℝ)(hc:Summable c)(hc0:∀i,0≤c i)
    (hInt:∀i o,Integrable (fun z=>actualOutputCoefficient o (T i z)) μ)
    (hcap:∀i,∑o:Finset Out,∫z,‖actualOutputCoefficient o (T i z)‖ ∂μ≤c i)
    (hActual:∀o:Finset Out,∀ᵐ z∂μ,
      (∑'i,actualOutputCoefficient o (T i z))=actualOutputCoefficient o (V z)):
    (∀o:Finset Out,HasSum
      (fun i=>actualOutputCoefficient o (actualCoefficientIntegral μ (T i)))
      (actualOutputCoefficient o (actualCoefficientIntegral μ V))) ∧
    actualExteriorL1 (actualCoefficientIntegral μ V)≤∑'i,c i:=by
  have h:=actualCountableHeldOutputIntegral μ
    (fun i o z=>actualOutputCoefficient o (T i z)) c hc hc0 hInt hcap
  have he:∀o:Finset Out,(∫z,∑'i,actualOutputCoefficient o (T i z) ∂μ)=
      ∫z,actualOutputCoefficient o (V z) ∂μ:=fun o=>integral_congr_ae (hActual o)
  simp_rw [he] at h
  simpa [actualExteriorL1,actualCoefficientIntegral_read] using h

end Step17Source.Occupied.Marked
