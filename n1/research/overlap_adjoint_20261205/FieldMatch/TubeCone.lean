import TubeDerivative

/-! # The forward spectral cone and the bounded external energy bands -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



def tubeCone : Set FourMomentum := {p | ‖p.2‖ ≤ p.1}

def tubeBand (d : ℝ) : Set FourMomentum := {p | p ∈ tubeCone ∧ p.1 ≤ d}

theorem tubeCone_meas : MeasurableSet tubeCone :=
  measurableSet_le measurable_snd.norm measurable_fst

theorem tubeBand_meas (d : ℝ) : MeasurableSet (tubeBand d) :=
  tubeCone_meas.inter (measurableSet_le measurable_fst measurable_const)

theorem tube_norm {p : FourMomentum} (hp : p ∈ tubeCone) : ‖p‖ = p.1 := by
  change ‖p.2‖ ≤ p.1 at hp
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans hp),max_eq_left hp]

theorem tube_band_damped (z : Tube) (d : ℝ) :
    tubeDamped (tubeBand d) z ((‖z‖+1)*d) 1 := by
  intro p hp
  have h := (Complex.re_le_norm (z p)).trans (z.le_opNorm p)
  rw [tube_norm hp.1] at h ⊢
  linarith [mul_le_mul_of_nonneg_left hp.2 (by positivity : 0 ≤ ‖z‖+1)]

theorem tube_band_bounded (z : Tube) (d : ℝ) :
    BoundedSymbol (tubeSymbol (tubeBand d) z) :=
  tube_bounded (tubeBand_meas d) (tube_band_damped z d) zero_lt_one

def tubeInside (z : Tube) : Prop := ∃ r : ℝ, 0 < r ∧ tubeDamped tubeCone z 0 r

theorem tubeInside.bounded {z : Tube} (hz : tubeInside z) :
    BoundedSymbol (tubeSymbol tubeCone z) := by
  obtain ⟨r,hr,a⟩ := hz
  exact tube_bounded tubeCone_meas a hr

theorem tube_open : IsOpen {z | tubeInside z} := by
  rw [Metric.isOpen_iff]
  rintro z ⟨r,hr,a⟩
  refine ⟨r/2,half_pos hr,?_⟩
  intro w hw
  rw [mem_ball,dist_eq_norm] at hw
  exact ⟨_,half_pos hr,by simpa only [add_sub_cancel] using tube_shift a hw.le⟩

def tubeRead (J : JointSpectrum H) (z : Tube) := J.read (tubeSymbol tubeCone z)

def tubeEnd (J : JointSpectrum H) (d : ℝ) (z : Tube) :=
  J.read (tubeSymbol (tubeBand d) ((-1/2 : ℂ) • z))

omit [CompleteSpace H] in
theorem tube_read_mul (J : JointSpectrum H) {z w : Tube} (a : tubeInside z)
    (b : tubeInside w) : tubeRead J z * tubeRead J w = tubeRead J (z+w) := by
  unfold tubeRead
  rw [← J.mul a.bounded b.bounded]
  apply congrArg J.read
  funext p
  by_cases h : p ∈ tubeCone <;> simp [tubeSymbol,h,Complex.exp_add]

omit [CompleteSpace H] in
theorem tube_end_cut (J : JointSpectrum H) (z : Tube) (d : ℝ) :
    tubeEnd J d z * J.cut d = tubeEnd J d z := by
  unfold tubeEnd JointSpectrum.cut
  rw [← J.mul (tube_band_bounded _ _) (energySymbol_bounded _)]
  apply congrArg J.read
  funext p
  by_cases h : p.1 ≤ d <;> simp [tubeSymbol,tubeBand,indicator,energySymbol,h]

#print axioms XuGap.EnergyUnits.tubeCone_meas
#print axioms XuGap.EnergyUnits.tubeBand_meas
#print axioms XuGap.EnergyUnits.tube_norm
#print axioms XuGap.EnergyUnits.tube_band_damped
#print axioms XuGap.EnergyUnits.tube_band_bounded
#print axioms XuGap.EnergyUnits.tubeInside.bounded
#print axioms XuGap.EnergyUnits.tube_open
#print axioms XuGap.EnergyUnits.tube_read_mul
#print axioms XuGap.EnergyUnits.tube_end_cut

end EnergyUnits
end XuGap
