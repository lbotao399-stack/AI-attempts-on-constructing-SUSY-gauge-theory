import BareParameters

/-!
# Integrable unsquared occupation densities, including zeros of the unmarked one
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

structure Column (a : Micro S) where
  test : Config a.side → ℝ
  scale : ℝ
  meas : Measurable test
  bound : ∀ A, 0 ≤ test A ∧ test A ≤ scale

def Micro.vac (a : Micro S) : Column a :=
  ⟨emptyRead,1,empty_meas _,empty_bound⟩

def Micro.pair (a : Micro S) (K : ℕ) : Column a :=
  ⟨doubleRead K a.mass,_,double_meas _ _,double_bound _ _⟩

def Column.density {a : Micro S} (y : Column a) (U : Config a.side) :=
  twistedGauge a.β U * y.test U

def Column.integral {a : Micro S} (y : Column a) :=
  ∫ U, y.density U ∂linkMeasure a.side

def Column.compensated {a : Micro S} (y : Column a) :=
  Real.exp (-a.u) * y.integral

variable {a : Micro S} (y : Column a)

theorem density_nonneg (U : Config a.side) : 0 ≤ y.density U :=
  mul_nonneg (gauge_positive _ _) (y.bound _).1

theorem density_bound (U : Config a.side) :
    y.density U ≤ Real.exp a.β ^ (6*a.side^4)*y.scale :=
  mul_le_mul (gauge_ceiling _ a.nonneg U) (y.bound U).2 (y.bound U).1 (by positivity)

theorem density_meas : Measurable y.density :=
  (measurable_twisted _).mul y.meas

theorem density_integrable : Integrable y.density (linkMeasure a.side) := by
  refine (integrable_const (Real.exp a.β ^ (6*a.side^4)*y.scale)).mono'
    (density_meas y).aestronglyMeasurable ?_
  exact Eventually.of_forall fun U => by
    rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg y U)]
    exact density_bound y U

theorem density_disjoint (a : Micro S) (K : ℕ) (U : Config a.side) :
    a.vac.density U * (a.pair K).density U = 0 := by
  change twistedGauge _ _ * emptyRead U * (twistedGauge _ _ * doubleRead K a.mass U) = 0
  by_cases z : doubleRead K a.mass U = 0
  · rw [z,mul_zero,mul_zero]
  rw [(fine_support K a.mass U z).2.2.2.2,mul_zero,zero_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.density_nonneg
#print axioms XuGap.MagneticGrid.density_bound
#print axioms XuGap.MagneticGrid.density_meas
#print axioms XuGap.MagneticGrid.density_integrable
#print axioms XuGap.MagneticGrid.density_disjoint
