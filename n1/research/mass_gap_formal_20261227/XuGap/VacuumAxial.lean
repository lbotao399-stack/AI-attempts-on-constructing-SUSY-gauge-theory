import XuGap.VacuumFrame
import XuGap.VacuumControl

/-!
# The four axial components and all polarized tests on one spectral space
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

abbrev AxialIndex := Fin 2 × Fin 2

def axialMatrix {Y : Type} [AddCommGroup Y] [Module ℂ Y] (b : AxialIndex → Y) :
    WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] Y :=
  spinColumn fun i => spinColumn fun j => b (i,j)

def axialCoefficients (u z : WeylPair) (i : AxialIndex) : ℂ := u i.1 * z i.2

theorem axialMatrix_sum {Y : Type} [AddCommGroup Y] [Module ℂ Y] (b : AxialIndex → Y)
    (u z : WeylPair) :
    axialMatrix b u z = ∑ i, axialCoefficients u z i • b i := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,axialMatrix,axialCoefficients,
    spinColumn,spinEval,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,
    LinearMap.smul_apply,smul_add,mul_smul]

def PointMultiplet.axialTest (F : PointMultiplet X.fields.susy V τ) :=
  axialMatrix (fun i => F.J i.1 i.2)

theorem PointMultiplet.axialTest_map (F : PointMultiplet X.fields.susy V τ)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] (f : V →ₗ[ℂ] Y) (u z : WeylPair) :
    f (F.axialTest u z) = ∑ i : AxialIndex, axialCoefficients u z i • f (F.J i.1 i.2) := by
  rw [PointMultiplet.axialTest,axialMatrix_sum,map_sum]
  simp only [map_smul]

theorem MultipletLabels.test_control (u z : WeylPair) :
    F.axialTest u z ∈ a.controlled a.axialMeasure := by
  rw [PointMultiplet.axialTest,axialMatrix_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (a.axial_control _ _)

def MultipletLabels.Fiber (J : Momentum → WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ]
    EuclideanSpace ℂ AxialIndex) : Prop :=
  (∀ u z, Measurable fun k => ‖J k u z‖^2) ∧
  ∀ᵐ k ∂a.axialMeasure, ∀ u z,
    Tendsto (fun r => ‖a.zoom a.axialMeasure k r (F.axialTest u z)‖^2)
      (𝓝[>] 0) (𝓝 (‖J k u z‖^2))

set_option maxHeartbeats 600000 in
theorem MultipletLabels.axial_frame :
    ∃ J, a.Fiber J := by
  obtain ⟨y,hy,h⟩ := a.finite_frame a.axialMeasure
    (fun i : AxialIndex => F.J i.1 i.2)
  refine ⟨fun k => axialMatrix (y k),?_,?_⟩
  · intro u z
    simp only [axialMatrix_sum]
    exact gram_norm_measurable (f := y) hy (axialCoefficients u z)
  filter_upwards [h] with k hk
  intro u z
  simp only [PointMultiplet.axialTest_map,axialMatrix_sum]
  exact gram_norm_limit (I := AxialIndex) (y := y k) (x := fun r i => a.zoom a.axialMeasure k r (F.J i.1 i.2)) hk (axialCoefficients u z)

theorem MultipletLabels.test_measure {J} (h : a.Fiber J) (u z : WeylPair) :
    spectralDensity a.axialMeasure (fun k => ‖J k u z‖^2) =
      a.spectral (F.axialTest u z) := by
  refine (withDensity_congr_ae ?_).trans (a.density_eq a.axialMeasure
    ((a.control_iff _ _).mp (a.test_control u z)))
  filter_upwards [h.2,a.zoom_limit a.axialMeasure (F.axialTest u z)] with k hk ht
  exact congrArg ENNReal.ofReal (tendsto_nhds_unique (hk u z) ht)

#print axioms XuGap.axialMatrix_sum
#print axioms XuGap.PointMultiplet.axialTest_map
#print axioms XuGap.MultipletLabels.test_control
#print axioms XuGap.MultipletLabels.axial_frame
#print axioms XuGap.MultipletLabels.test_measure

end XuGap
