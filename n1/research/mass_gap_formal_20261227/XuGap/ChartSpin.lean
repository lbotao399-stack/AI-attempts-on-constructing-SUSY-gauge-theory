import XuGap.AxialReading
import XuGap.ChartAssembly

/-!
# The spin cover on the actual two-point measure

All densities come from the same Hilbert spectral representation.
The continuum transformation law is on the axial point form.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}

variable [MeasurableSpace Λ] (C : MultipletChart Z F)
    (D : SpectralCoordinates J μ Y C.vacuumScope) (B : SpinKinematics Z.action)
    (h : C.axialCovariance B)

omit [MeasurableSpace Λ] in
theorem MultipletChart.axial_density (v : WeylPair × WeylPair) :
    spectralDensity μ (fun p => axialWeight (fun k => F.axialForm (C.amplitude D k)) p v) =
      C.density D (F.axialState v) := by
  simp only [density,axialWeight,F.axialState_map]

def MultipletChart.orbit :
    SpectralOrbit Λ μ (axialWeight (fun k => F.axialForm (C.amplitude D k))) where
  act := Z.action.onMomenta
  row := B.row
  act_mul := Z.action.onMomenta_mul
  row_mul := B.row_mul
  nonneg _ _ := sq_nonneg _
  cont := C.test_continuous D
  cr := B.row_continuous
  base v := C.test_measurable D (k := id) (v := fun _ => v) measurable_id measurable_const
  joint v := C.test_measurable D B.momMeas ((B.row_measurable v).comp measurable_fst)
  cov g v := by
    rw [C.axial_density D,C.axial_density D,C.push_density D (h g v)]

theorem MultipletChart.cover : SpinCover (C.orbit D B h) where
  covers M hm := by
    obtain ⟨g,hg⟩ := B.full M hm
    refine ⟨g,fun u z => ?_⟩
    rw [← hg]
    rfl
  one := B.row_one
  symbol g k v := B.dual g k v.1 v.2

#print axioms XuGap.MultipletChart.axial_density
#print axioms XuGap.MultipletChart.cover

end XuGap
