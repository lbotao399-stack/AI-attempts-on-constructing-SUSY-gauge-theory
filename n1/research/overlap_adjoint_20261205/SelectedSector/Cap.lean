import SelectedSector.Patch
import XuGap.ActualOriginalPoincareFiber
import XuGap.AxialTransform
import XuGap.RotationChoice
import XuGap.CapLift

/-! No extra cap chart. Momentum measurability from the same spin
kinematics and the raw linear action supply continuity at every point,
hence a section continuous at the north pole. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {L : Type} [Group L] [TopologicalSpace L] [MeasurableSpace L]
    [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L] [SecondCountableTopology L]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} (U : ActualOriginalPoincareFiber (L:=L) S)
    (B : SpinKinematics U.action)

omit [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L] [SecondCountableTopology L] in
include B in
theorem orbit_measurable (p : FourMomentum) : Measurable (fun g => U.G g p) := by
  have h := splitPosition_continuous.measurable.comp
    (B.momMeas.comp (measurable_id.prodMk (measurable_const (a:=jointVector p))))
  change Measurable (fun g => splitPosition (jointVector
    (U.action.momentum g (splitPosition (jointVector p))))) at h
  simpa only [split_joint,U.sameG] using h

include B in
theorem orbit_at_one (p : FourMomentum) : ContinuousAt (fun g => U.G g p) 1 := by
  let b := Module.finBasis ℝ FourMomentum
  let X := (Fin (Module.finrank ℝ FourMomentum) → FourMomentum) × FourMomentum
  let f : L → X := fun g => (fun i => U.G g (b i),U.G g⁻¹ p)
  have hf : Measurable f := (measurable_pi_lambda _ (fun i =>
    orbit_measurable U B (b i))).prodMk ((orbit_measurable U B p).comp measurable_inv)
  let t : X × X → FourMomentum := fun x => ∑ i, b.repr x.2.2 i • x.1.1 i
  have ht : Continuous t := by
    apply continuous_finset_sum
    intro i _
    exact ((b.coord i).continuous_of_finiteDimensional.comp
      (continuous_snd.comp continuous_snd)).smul ((continuous_apply i).comp
        (continuous_fst.comp continuous_fst))
  letI : BorelSpace (Fin (Module.finrank ℝ FourMomentum) → FourMomentum) :=
    Pi.borelSpace (X:=fun _ => FourMomentum)
  letI : OpensMeasurableSpace X := Prod.opensMeasurableSpace
  apply continuous_patch f hf t ht
  intro g k
  rw [div_eq_mul_inv,U.GMul]
  change U.G g (U.G k⁻¹ p) = ∑ i, b.repr (U.G k⁻¹ p) i • U.G g (b i)
  conv_lhs => rw [←b.sum_repr (U.G k⁻¹ p)]
  rw [map_sum]
  simp_rw [map_smul]

include B in
theorem orbit_continuous (p : FourMomentum) : Continuous (fun g => U.G g p) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  have h : Tendsto (fun g => g/k) (𝓝 k) (𝓝 1) := by
    simpa only [div_eq_mul_inv,mul_inv_cancel,id_eq] using
      (continuous_id.mul (continuous_const (y:=k⁻¹))).tendsto k
  have a := (orbit_at_one U B (U.G k p)).tendsto.comp h
  simp only [Function.comp_def,←U.GMul,div_mul_cancel,one_mul] at a
  exact a

def cap (B : SpinKinematics U.action) : CapLift U.action := by
  have h := U.action.rotation_chart (orbit_continuous U B)
  exact ⟨fun u v => h.choose (u,v),h.choose_spec.1,h.choose_spec.2.1,
    fun u v _ => h.choose_spec.2.2 (u,v)⟩

#print axioms XuGap.SelectedSector.orbit_measurable
#print axioms XuGap.SelectedSector.orbit_at_one
#print axioms XuGap.SelectedSector.orbit_continuous
#print axioms XuGap.SelectedSector.cap
end XuGap.SelectedSector
