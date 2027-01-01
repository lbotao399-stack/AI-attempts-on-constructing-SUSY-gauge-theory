import B7ActualOldOriginalBareFamilyAPMatch432
import MagneticVacuum.Strict
import XuGap.ActualU1FiniteWellDefined

/-! Actual original bare A/P collar-times-Pf integrability at β=0:
reuse proved original regulator integrability, not arbitrary new weight.
Source-only exact target import. -/
noncomputable section
namespace B7ActualOldBarePartition
open XuGap LatticeGap XuGap.ActualFiniteSU2OverlapU01 MeasureTheory

theorem actual_faceCollar_weight_integrable (g:Geometry):
    Integrable (fun U:Config g.n=>(faceCollar U:ℂ)*vacuum U 0) (linkMeasure g.n):=by
  let r:ActualU1FiniteRegulator:=⟨g,1,one_pos,0,le_rfl⟩
  have h:=actualU1_vacuum_integrable r
  change Integrable (fun U:Config g.n=>(gaugeDensity 0 U:ℂ)*vacuum U 0) (linkMeasure g.n) at h
  have he:∀U:Config g.n,gaugeDensity 0 U=faceCollar U:=by
    intro U
    rw [real_gauge_factor]
    simp
  simpa only [he] using h

theorem actual_magneticFaceCollar_weight_integrable (g:Geometry):
    Integrable (fun U:Config g.n=>(magneticFaceCollar U:ℂ)*
      LatticeGap.Magnetic.berezin U 0 1) (linkMeasure g.n):=by
  have hc:Continuous (MagneticVacuum.weight g 0):=LatticeDag.Periodic.berezin_continuous 0 0 1
  have h:=hc.integrable_of_hasCompactSupport (μ:=linkMeasure g.n)
    (HasCompactSupport.of_compactSpace (MagneticVacuum.weight g 0))
  have he:∀U:Config g.n,LatticeGap.Magnetic.gaugeDensity 0 U=magneticFaceCollar U:=by
    intro U
    rw [real_magnetic_gauge_factor]
    simp
  simpa [MagneticVacuum.weight,he] using h

end B7ActualOldBarePartition
