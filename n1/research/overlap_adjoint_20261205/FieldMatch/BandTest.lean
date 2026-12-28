import PairRemainder
import ChartDerivative

/-!
# Graded physical tests

A test at a finite energy consists of continuous linear functionals of
both parity blocks. Taking the same functional twice reads the full field.
Tests with one functional zero distinguish the two parities.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ one : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]

structure BandTest (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  d : ℝ
  nonneg : 0 ≤ d
  probe : Bool → (H →L[ℂ] H) →L[ℂ] ℂ

def BandTest.both {d : ℝ} (hd : 0 ≤ d) (f : (H →L[ℂ] H) →L[ℂ] ℂ) : BandTest H :=
  ⟨d,hd,fun _ => f⟩

def band_eval (C : MultipletChart Z₀ F) (i : Y →ₗ[ℂ] V) (j : BandTest H) : Y →ₗ[ℂ] ℂ :=
  ((j.probe false).toLinearMap.comp ((C.part false j.d).comp i)) +
  ((j.probe true).toLinearMap.comp ((C.part true j.d).comp i))

theorem both_eval (C : MultipletChart Z₀ F) (i : Y →ₗ[ℂ] V) {d : ℝ} (hd : 0 ≤ d)
    (f : (H →L[ℂ] H) →L[ℂ] ℂ) (v : Y) :
    band_eval C i (.both hd f) v = f (C.full (i v) d) := by
  rw [C.split,map_add]
  rfl

def band_separation (C : MultipletChart Z₀ F) (i : Y →ₗ[ℂ] V) : Prop :=
  ∀ v w, (∀ d : ℝ, 0 ≤ d → C.full (i v) d = C.full (i w) d) → v = w

def band_tests (C : MultipletChart Z₀ F) (i : Y →ₗ[ℂ] V) (h : band_separation C i) :
    Separated (BandTest H) Y where
  eval := band_eval C i
  detects := by
    intro v w e
    apply h
    intro d hd
    apply (NormedSpace.eq_iff_forall_dual_eq ℂ).mpr
    intro f
    simpa only [both_eval] using e (.both hd f)

theorem even_eval (C : MultipletChart Z₀ F) (i : Y →ₗ[ℂ] V) (j : BandTest H)
    {v : Y} (h : SingleParity F false (i v)) :
    band_eval C i j v = j.probe false (C.full (i v) j.d) := by
  change j.probe false (C.part false j.d (i v)) + j.probe true (C.part true j.d (i v)) = _
  have z : C.part true j.d (i v) = 0 := C.absent h j.d
  rw [z,map_zero,add_zero,C.single h]

def vacuum_band (Z₀ : ContinuumSector J L ι) : BandTest H :=
  .both (le_refl 0) ((innerSL ℂ (Z₀.fields.vacuum:H)).comp
    (ContinuousLinearMap.apply ℂ H (Z₀.fields.vacuum:H)))

theorem vacuum_band_eval (C : MultipletChart Z₀ F) (i : Y →ₗ[ℂ] V) (v : Y) :
    band_eval C i (vacuum_band Z₀) v = C.point (i v) Z₀.fields.vacuum Z₀.fields.vacuum := by
  rw [vacuum_band,both_eval]
  have e := C.vacuum_entry (le_refl 0) (i v) Z₀.fields.vacuum
  rw [show (J.input 0).includeBand Z₀.fields.vacuum = Z₀.fields.vacuum from
    Subtype.ext (J.cut_ground Z₀.ground (le_refl 0))] at e
  exact e

def pair_test (C : MultipletChart Z₀ F) (φ : V) (j : BandTest H) (t : ℝ) :=
  j.probe false (angular_mean C φ j.d t)

#print axioms XuGap.EnergyUnits.both_eval
#print axioms XuGap.EnergyUnits.even_eval
#print axioms XuGap.EnergyUnits.vacuum_band_eval
end EnergyUnits
end XuGap
