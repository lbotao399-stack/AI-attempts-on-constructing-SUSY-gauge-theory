import WilsonPatch.Pressure

/-!
# Wilson action and exact change of coupling on the actual Haar integral
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


open Finset
variable {n : ℕ} [NeZero n]

def deficit (w : Twist n) (f : Face n) (A : Config n) :=
  if f.2.1 < f.2.2 then 1 - scalar (route w f A) else 0

def wilsonEnergy (w : Twist n) (A : Config n) := ∑ f : Face n, deficit w f A

theorem energy_chords (w : Twist n) (A : Config n) :
    wilsonEnergy w A =
      ∑ f : Face n, if f.2.1 < f.2.2 then chord (route w f A)^2/2 else 0 := by
  apply Finset.sum_congr rfl
  intro f _
  unfold deficit chord
  rw [fundamental_chord_sq,scalar_real]
  split <;> ring

theorem energy_pos (w : Twist n) (A : Config n) : 0 ≤ wilsonEnergy w A := by
  rw [energy_chords]
  exact Finset.sum_nonneg fun f _ => by split <;> positivity

theorem energy_cont (w : Twist n) : Continuous (wilsonEnergy w) := by
  apply continuous_finset_sum
  intro f _
  unfold deficit
  split
  · exact continuous_const.sub (continuous_scalar.comp (route_cont _ _))
  · exact continuous_const

def reduced (w : Twist n) (β : ℝ) (A : Config n) := jointGauge w β A / baseline β n

theorem factored_plane (w : Twist n) (β : ℝ) (A : Config n) (f : Face n) :
    smoothed w β A f =
      uniformPlane (Real.exp β) f.2.1 f.2.2 *
      (Real.exp (-β * deficit w f A) * smoothed w 0 A f) := by
  unfold smoothed uniformPlane deficit
  split
  · simp only [plaquetteWeight,zero_div,zero_mul,Real.exp_zero,one_mul,
      scalar_real,←mul_assoc,←Real.exp_add]
    congr 2
    ring
  · simp

theorem factored_gauge (w : Twist n) (β : ℝ) (A : Config n) :
    jointGauge w β A = (Real.exp β)^(6*n^4) *
      (Real.exp (-β*wilsonEnergy w A)*jointGauge w 0 A) := by
  have v : (∏ f : Face n, uniformPlane (Real.exp β) f.2.1 f.2.2) = (Real.exp β)^(6*n^4) := by
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_prod_type (α₁:=Fin 4) (α₂:=Fin 4)]
    exact planes _
  unfold jointGauge
  simp_rw [factored_plane w β]
  rw [Finset.prod_mul_distrib,v,Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum]
  rfl

theorem factored_level (β : ℝ) (n : ℕ) :
    baseline β n = (Real.exp β)^(6*n^4) * baseline 0 n := by
  simp [baseline,level,mul_pow]

theorem reduced_zero (w : Twist n) (β : ℝ) (A : Config n) :
    reduced w β A = Real.exp (-β*wilsonEnergy w A) * reduced w 0 A := by
  rw [reduced,factored_gauge w β,factored_level β,mul_div_mul_left _ _ (pow_pos
    (Real.exp_pos _) _).ne',reduced,mul_div_assoc]

theorem tilt (w : Twist n) (a b : ℝ) (A : Config n) :
    reduced w a A = Real.exp ((b-a)*wilsonEnergy w A) * reduced w b A := by
  rw [reduced_zero w a,reduced_zero w b,←mul_assoc,←Real.exp_add]
  congr 2
  ring

#print axioms XuGap.MagneticGrid.WilsonPatch.deficit
#print axioms XuGap.MagneticGrid.WilsonPatch.wilsonEnergy
#print axioms XuGap.MagneticGrid.WilsonPatch.energy_chords
#print axioms XuGap.MagneticGrid.WilsonPatch.energy_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.energy_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.reduced
#print axioms XuGap.MagneticGrid.WilsonPatch.factored_plane
#print axioms XuGap.MagneticGrid.WilsonPatch.factored_gauge
#print axioms XuGap.MagneticGrid.WilsonPatch.factored_level
#print axioms XuGap.MagneticGrid.WilsonPatch.reduced_zero
#print axioms XuGap.MagneticGrid.WilsonPatch.tilt

end XuGap.MagneticGrid.WilsonPatch
