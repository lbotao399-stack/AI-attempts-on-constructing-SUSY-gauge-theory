import BareGauge

/-!
# Both microscopic densities before auxiliary transport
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
open XuGap.NativePTransitions947 (Mat U gamma)
open XuGap.NativePSU2947 (SU SU_mul SU_inv gamma_SU)
open XuGap.ActualU1GaugeAdmissionU01 (fundamental_trace_le)
variable [NeZero n]

def emptyRead (A : Config n) := (⟪plusKet n,fineKet A⟫_ℂ).re

def doubleRead (K : ℕ) (c : ℝ) (A : Config n) :=
  (barePair (plusKet n) (fineKet A) (gridProbe n 0 K) (gridProbe n Real.pi K) c).re

theorem empty_meas (n : ℕ) [NeZero n] : Measurable (emptyRead (n:=n)) :=
  measurable_reading (fun v => (⟪plusKet n,v⟫_ℂ).re)
    (Complex.continuous_re.comp (continuous_const.inner continuous_id))

theorem double_meas (K : ℕ) (c : ℝ) : Measurable (doubleRead (n:=n) K c) :=
  measurable_reading (fun v => (barePair (plusKet n) v (gridProbe n 0 K)
    (gridProbe n Real.pi K) c).re) (Complex.continuous_re.comp (continuous_marked _ _ _ _))

theorem empty_bound (A : Config n) : 0 ≤ emptyRead A ∧ emptyRead A ≤ 1 := by
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨_,y,d⟩ := fine_choice A
  rw [emptyRead,e,d]
  exact ⟨(vacuum_sign a y).1,(vacuum_sign a y).2.1⟩

theorem double_bound (K : ℕ) (c : ℝ) (A : Config n) :
    0 ≤ doubleRead K c A ∧ doubleRead K c A ≤ c^2*(3*(n:ℝ)^4)^2 := by
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨_,y,d⟩ := fine_choice A
  rw [doubleRead,e,d]
  exact ⟨(bare_positive a y (fun x => (profile_unit _).1) (fun x => (profile_unit _).1) c).1,
    (Complex.re_le_norm _).trans (bare_bound a y (probe_unit _ _ _) (probe_unit _ _ _) c)⟩

theorem fine_support (K : ℕ) (c : ℝ) (A : Config n) (nz : doubleRead K c A ≠ 0) :
    finrank ℂ (periodicSpace A) + 4 = 6*n^4 ∧
    Function.Injective (plusRead (physicalPlus n) (periodicSpace A)) ∧
    finrank ℂ ↥((periodicSpace A)ᗮ ⊓ physicalPlus n) = 4 ∧
    periodicSpace A ⊓ (physicalPlus n)ᗮ = ⊥ ∧ emptyRead A = 0 := by
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨_,y,d⟩ := fine_choice A
  rw [doubleRead,e,d] at nz
  rw [emptyRead,e,d]
  obtain ⟨s,u,t,r,h⟩ := pair_sector a y
    (f:=gridProbe n 0 K) (g:=gridProbe n Real.pi K) (c:=c)
    (fun h => nz (by rw [h,Complex.zero_re]))
  exact ⟨s,u,t,r,by rw [h,Complex.zero_re]⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.empty_meas
#print axioms XuGap.MagneticGrid.double_meas
#print axioms XuGap.MagneticGrid.empty_bound
#print axioms XuGap.MagneticGrid.double_bound
#print axioms XuGap.MagneticGrid.fine_support
