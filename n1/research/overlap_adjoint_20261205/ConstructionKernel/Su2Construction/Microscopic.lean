import Su2Construction.Regulated
import Su2Construction.LocalStatement
import Su2Construction.Locality
import Su2Construction.Energy

/-! The same arbitrary finite data simultaneously supply A01–A08 and B01. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

open scoped ComplexOrder
open ActualU1WilsonGapAlgebraU01 ActualU1WilsonFrameU01

theorem proveLocalityLaw (r : FixedRegulator) (m : ℝ) (hm : 0 ≤ m) : LocalityLaw r m where
  plaquette_local := fun U V x μ ν h => ⟨(plaquette_local U V x μ ν h).1,
    (plaquette_local U V x μ ν h).2 r.beta⟩
  wilson_rows := wilson_rows
  polynomial_rows := polynomial_rows
  kernel_rows := fun L => kernel_rows L m
  overlap_tail := overlap_tail r.beta
  kernel_tail := kernel_tail r.beta m
  off_diagonal := off_diagonal r.beta m
  local_dependence := local_dependence r.beta m
  no_extra_soft_modes := no_extra_soft_modes
  free_energy := free_energy
  full_source := fun U ha => ((finite_stage r m hm).sources.saturation_all_masses U ha).1

theorem microscopic_construction : MicroscopicConstruction := by
  refine ⟨regulated_construction,?_,uniform_cutoff,?_⟩
  · intro r m hm
    obtain ⟨stage,haar⟩ := regulated_construction.2.1 r m hm
    exact ⟨stage,haar,proveLocalityLaw r m hm⟩
  · intro s
    obtain ⟨stage,haar,read⟩ := regulated_construction.2.2 s
    exact ⟨stage,haar,proveLocalityLaw s.reference s.mass (residual_mass_nonneg s),read⟩

#print axioms microscopic_construction

end XuGap.Su2Construction
end
