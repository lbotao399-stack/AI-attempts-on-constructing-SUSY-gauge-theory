import SeaRatio.Change

/-! A positive excess measure controlling every test on the same observations. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d C : ℝ}

def excessLaw (μ ν : Measure X) (d : ℝ) := ν - ENNReal.ofReal (1-d) • μ

structure Control (μ ν : Measure X) (d C : ℝ) : Prop where
  lo : 0 ≤ d
  hi : d ≤ 1
  bound : μ.real Set.univ ≤ C
  minor : ENNReal.ofReal (1-d) • μ ≤ ν
  cost : ν.real Set.univ - (1-d) * μ.real Set.univ ≤ d * C

theorem scaled_finite (μ : Measure X) [IsFiniteMeasure μ] (k : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal k • μ) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [IsFiniteMeasure ν] in
theorem split_law (p : Control μ ν d C) :
    excessLaw μ ν d + ENNReal.ofReal (1-d) • μ = ν :=
  by
    haveI := scaled_finite μ (1-d)
    exact Measure.sub_add_cancel_of_le p.minor

theorem excess_finite (μ ν : Measure X) [IsFiniteMeasure ν] (d : ℝ) :
    IsFiniteMeasure (excessLaw μ ν d) :=
  isFiniteMeasure_of_le _ (show excessLaw μ ν d ≤ ν from Measure.sub_le)

theorem excess_event (p : Control μ ν d C) (E : Set X) :
    (excessLaw μ ν d).real E = ν.real E - (1-d) * μ.real E := by
  haveI := excess_finite μ ν d
  haveI := scaled_finite μ (1-d)
  have e := congrArg (fun m : Measure X => m.real E) (split_law p)
  dsimp only at e
  rw [measureReal_add_apply,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.hi)] at e
  linarith only [e]

theorem event_range (p : Control μ ν d C) (E : Set X) :
    |ν.real E - μ.real E| ≤ d * C := by
  haveI := excess_finite μ ν d
  have a := mul_le_mul_of_nonneg_left ((measureReal_mono (μ:=μ) (Set.subset_univ E)).trans p.bound) p.lo
  have b := mul_nonneg p.lo (measureReal_nonneg (μ:=μ) (s:=E))
  have l : 0 ≤ (excessLaw μ ν d).real E := measureReal_nonneg
  have u := measureReal_mono (μ:=excessLaw μ ν d) (Set.subset_univ E)
  rw [excess_event p E] at l u
  rw [excess_event p Set.univ] at u
  exact abs_le.mpr ⟨by linarith only [a,l], by linarith only [b,u,p.cost]⟩

#print axioms XuGap.SeaRatio.excessLaw
#print axioms XuGap.SeaRatio.Control
#print axioms XuGap.SeaRatio.scaled_finite
#print axioms XuGap.SeaRatio.split_law
#print axioms XuGap.SeaRatio.excess_finite
#print axioms XuGap.SeaRatio.excess_event
#print axioms XuGap.SeaRatio.event_range

end XuGap.SeaRatio
