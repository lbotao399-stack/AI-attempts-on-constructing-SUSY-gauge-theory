import WilsonPatch.HaarFaces
import WilsonPatch.HaarBound

/-!
# A joint upper bound for the actual collar and exponential product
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
variable {n : ℕ} [NeZero n] {β : ℝ}

def relative (c : CollarConstant) (β D : ℝ) := Real.exp (-6*(c.κ+β/2)*D^2)
def baseline (β : ℝ) (n : ℕ) := level β ^ (6*n^4)
def baseFloor (c : CollarConstant) (β D : ℝ) (n : ℕ) := baseline β n * relative c β D

theorem baseline_pos (β : ℝ) (n : ℕ) : 0 < baseline β n := pow_pos (level_pos β) _

theorem floor_pos (c : CollarConstant) (β D : ℝ) (n : ℕ) : 0 < baseFloor c β D n :=
  mul_pos (baseline_pos β n) (Real.exp_pos _)

def uniformPlane (t : ℝ) (i j : Fin 4) := if i < j then t else 1

omit [NeZero n] in
theorem planes (t : ℝ) :
    (∏ _ : Site n, ∏ i : Fin 4, ∏ j : Fin 4, uniformPlane t i j) = t^(6*n^4) := by
  have e : (∏ i : Fin 4, ∏ j : Fin 4, uniformPlane t i j) = t^6 := by
    simp [uniformPlane,Fin.prod_univ_four]
    ring
  rw [e,prod_const,card_univ,←pow_mul]
  congr 1
  simp [Site]
  ring

def smoothed (w : Twist n) (β : ℝ) (A : Config n) (f : Face n) :=
  uniformPlane (plaquetteWeight β (fundamental (route w f A))) f.2.1 f.2.2

def jointGauge (w : Twist n) (β : ℝ) (A : Config n) := ∏ f : Face n, smoothed w β A f

def skeleton (w : Twist n) (β : ℝ) (A : Config n) :=
  ∏ r ∈ pivots n, heat β (route w (picked r) A)

def polarGain (β : ℝ) (n : ℕ) := meanHeat β ^ (3*n^4-3)

theorem polar_bound (h : 0 ≤ β) (n : ℕ) :
    polarGain β n ^ 2 * ((2*β+3)^3)^(3*n^4-3) ≤ (27:ℝ)^(3*n^4-3) := by
  rw [polarGain,←pow_mul,mul_comm (3*n^4-3),pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (haar_upper h) _

theorem joint_pos (w : Twist n) (β : ℝ) (A : Config n) (f : Face n) :
    0 ≤ smoothed w β A f := by
  unfold smoothed uniformPlane
  split
  · exact mul_nonneg (Real.exp_pos _).le (ActualU2GaugeMass.collar_nonnegative _)
  · exact zero_le_one

theorem factor_gauge (w : Twist n) (c : CollarConstant) (h : 0 ≤ β) (A : Config n) :
    jointGauge w β A ≤ baseline β n * skeleton w β A := by
  let s := (pivots n).image picked
  let v (f : Face n) := uniformPlane (level β) f.2.1 f.2.2
  let q (f : Face n) := if f ∈ s then heat β (route w f A) else 1
  have a (f : Face n) : smoothed w β A f ≤ v f * q f := by
    by_cases t : f ∈ s
    · obtain ⟨r,b,rfl⟩ := mem_image.mp t
      have e := (top _ b).orient
      simp only [smoothed,v,uniformPlane,if_pos e,q,if_pos t]
      exact plane_heat c _ _
    · simp only [smoothed,v,q,if_neg t,mul_one,uniformPlane]
      split
      · exact upper_plane c h _
      · exact le_rfl
  have u : (∏ f : Face n, v f) = baseline β n := by
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_prod_type (α₁:=Fin 4) (α₂:=Fin 4)]
    exact planes _
  have r : (∏ f : Face n, q f) = skeleton w β A := by
    change (∏ f : Face n, if f ∈ s then heat β (route w f A) else 1) = _
    rw [←prod_filter,show univ.filter (· ∈ s) = s from by ext; simp]
    exact prod_image unique_faces
  rw [←u,←r,←prod_mul_distrib]
  exact prod_le_prod (fun f _ => joint_pos w β A f) fun f _ => a f

#print axioms XuGap.MagneticGrid.WilsonPatch.relative
#print axioms XuGap.MagneticGrid.WilsonPatch.baseline
#print axioms XuGap.MagneticGrid.WilsonPatch.baseFloor
#print axioms XuGap.MagneticGrid.WilsonPatch.baseline_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.floor_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.uniformPlane
#print axioms XuGap.MagneticGrid.WilsonPatch.planes
#print axioms XuGap.MagneticGrid.WilsonPatch.smoothed
#print axioms XuGap.MagneticGrid.WilsonPatch.jointGauge
#print axioms XuGap.MagneticGrid.WilsonPatch.skeleton
#print axioms XuGap.MagneticGrid.WilsonPatch.polarGain
#print axioms XuGap.MagneticGrid.WilsonPatch.polar_bound
#print axioms XuGap.MagneticGrid.WilsonPatch.joint_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.factor_gauge

end XuGap.MagneticGrid.WilsonPatch
